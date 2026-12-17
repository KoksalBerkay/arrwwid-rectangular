#!/usr/bin/env python3
"""Exact integer/rational construction and finite regression checks.

No third-party libraries. The finite checks illustrate, but do not establish,
the dimension-independent results proved in the paper.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import prod
from random import Random


@dataclass(frozen=True, slots=True)
class Box:
    lo: tuple[int, ...]
    hi: tuple[int, ...]
    entry: int = 0

    def gate(self, exit_gate: bool = False) -> tuple[int, ...]:
        return tuple(self.hi[i] if bool(self.entry & (1 << i)) != exit_gate
                     else self.lo[i] for i in range(len(self.lo)))

    def volume_units(self) -> int:
        return prod(b - a for a, b in zip(self.lo, self.hi))


def parameters(d: int) -> tuple[int, int, int]:
    assert d >= 2
    p = 2 * 32 ** (d - 1)
    return p, 12 * p, 96 * p


def ceildiv(a: int, b: int) -> int:
    return -((-a) // b)


def cuts(b: Box, j: int, s: int, step: int, p: int) -> tuple[int, int]:
    """Coordinates in the global finest grid for the current build."""
    c = 0
    for i, ai in enumerate(b.lo):
        if i != j:
            c = 32 * c + ((4 * ai) // s) % 32
    residue = 2 * c + 1
    a, length = b.lo[j], b.hi[j] - b.lo[j]

    def choose(numerator: int, denominator: int) -> int:
        first = ceildiv(denominator * a + numerator * length,
                        denominator * step)
        return step * (first + (residue - first) % p)

    return choose(1, 4), choose(2, 3)


def slabs(b: Box, j: int, t1: int, t2: int) -> tuple[Box, ...]:
    corners = b.lo[j], t1, t2, b.hi[j]
    order = (2, 1, 0) if b.entry & (1 << j) else (0, 1, 2)
    transverse = ((1 << len(b.lo)) - 1) ^ (1 << j)
    result = []
    for seq, k in enumerate(order):
        lo, hi = list(b.lo), list(b.hi)
        lo[j], hi[j] = corners[k:k + 2]
        result.append(Box(tuple(lo), tuple(hi),
                          b.entry ^ (transverse if seq == 1 else 0)))
    return tuple(result)


def balls_cutoff(r: Fraction, k: int) -> int:
    if r <= 0:
        raise ValueError("Radius must be positive")
    n = 0
    while 2 * r < Fraction(1, k * 4 ** (n + 1)):
        n += 1
    return n


def cover_ball(center: tuple[Fraction, ...], r: Fraction):
    """Return exact closed time intervals covering a Euclidean query ball.

    The limiting scan, rather than any approximation to it, defines the scan
    order. Bounds of returned intervals are rational and volume-parameterized.
    """
    center, r = tuple(map(Fraction, center)), Fraction(r)
    d = len(center)
    if not all(r <= c <= 1 - r for c in center) or r <= 0:
        raise ValueError("The positive-radius ball must lie in the unit cube")
    p, k, _ = parameters(d)
    n = balls_cutoff(r, k)
    u = k * 4 ** n
    coords, rad = tuple(c * u for c in center), r * u
    denominator = u ** d

    def intersect(b):
        return sum(max(a - c, c - z, 0) ** 2
                   for a, z, c in zip(b.lo, b.hi, coords)) <= rad ** 2

    def go(b, m, start):
        if not intersect(b):
            return
        if m > n:
            yield (Fraction(start, denominator),
                   Fraction(start + b.volume_units(), denominator))
            return
        step = 4 ** (n - m)
        s = k * step
        j = next((i for i in range(d) if b.hi[i] - b.lo[i] > s), None)
        if j is None:
            yield from go(b, m + 1, start)
        else:
            for child in slabs(b, j, *cuts(b, j, s, step, p)):
                yield from go(child, m, start)
                start += child.volume_units()

    return tuple(go(Box((0,) * d, (u,) * d), 1, 0))


def regress(d: int, n: int, query_count: int) -> dict[str, int]:
    p, k, modulus = parameters(d)
    u = k * 4 ** n
    root = Box((0,) * d, (u,) * d)
    sites: dict = defaultdict(list)
    checkpoints = []
    prev = root.gate()
    leaves = total = 0
    rng = Random(401 + d)

    def go(b: Box, m: int, path_in_level: int):
        nonlocal total, leaves, prev
        if m > n:
            assert b.gate() == prev, (b, prev)
            prev = b.gate(exit_gate=True)
            total += b.volume_units()
            leaves += 1
            if len(checkpoints) < query_count:
                checkpoints.append(b.gate())
            elif rng.randrange(8) == 0:
                checkpoints[rng.randrange(query_count)] = b.gate()
            return
        delta = 4 ** (n - m)
        s = k * delta
        assert all(s < 4 * (hi - lo) <= 16 * s
                   for lo, hi in zip(b.lo, b.hi))
        j = next((i for i in range(d) if b.hi[i] - b.lo[i] > s), None)
        if j is None:
            go(b, m + 1, 0)
            return
        assert path_in_level < 2 * d
        x, y = cuts(b, j, s, delta, p)
        a, le = b.lo[j], b.hi[j] - b.lo[j]
        assert le <= 4 * (x-a) and 3 * (x-a) <= le
        assert 2 * le <= 3 * (y-a) and 4 * (y-a) <= 3 * le
        a_cut, b_cut = x, y
        # Recover the same local offsets from residues rather than positions.
        residue_lo = tuple((ai // delta) % modulus * delta for ai in b.lo)
        residue_hi = tuple(r + h - l for r, l, h in zip(residue_lo, b.lo, b.hi))
        rx, ry = cuts(Box(residue_lo, residue_hi, b.entry), j, s, delta, p)
        assert a_cut - a == rx - residue_lo[j]
        assert b_cut - a == ry - residue_lo[j]
        for t in (x, y):
            assert t % delta == 0 and t // delta % 2 == 1
            for old_depth, old in sites[j, t]:
                assert old_depth == m
                sep = max(max(old.lo[i] - b.hi[i], b.lo[i] - old.hi[i])
                          for i in range(d) if i != j)
                assert sep >= delta, (m, j, t, b, old)
            sites[j, t].append((m, b))
        next_boxes = slabs(b, j, x, y)
        assert sum(c.volume_units() for c in next_boxes) == b.volume_units()
        assert next_boxes[0].gate() == b.gate()
        assert next_boxes[-1].gate(True) == b.gate(True)
        assert all(u.gate(True) == v.gate() for u, v in zip(next_boxes, next_boxes[1:]))
        for c in next_boxes:
            go(c, m, path_in_level + 1)

    def count_cube(b, m, pt):
        # Center at pt, radius 1/4 of one final grid unit in sup norm.
        if any(4 * a > 4 * c + 1 or 4 * z < 4 * c - 1
               for a, z, c in zip(b.lo, b.hi, pt)):
            return 0
        if m > n:
            return 1
        delta = 4 ** (n - m)
        s = k * delta
        j = next((i for i in range(d) if b.hi[i] - b.lo[i] > s), None)
        if j is None:
            return count_cube(b, m + 1, pt)
        return sum(count_cube(c, m, pt)
                   for c in slabs(b, j, *cuts(b, j, s, delta, p)))

    go(root, 1, 0)
    assert total == u ** d and prev == root.gate(True)
    peak = max(count_cube(root, 1, pt) for pt in checkpoints)
    assert peak <= d + 1
    return {"dimension": d, "depth": n, "leaves": leaves,
            "axis_coordinates": len(sites), "cube_queries": query_count,
            "peak": peak}


if __name__ == "__main__":
    for d, n, q, expected in [(2, 3, 1600, 13143), (3, 2, 3000, 24389),
                              (4, 1, 2000, 6561)]:
        out = regress(d, n, q)
        assert out["leaves"] == expected and out["peak"] == d + 1, out
        print(out)
    rational_examples = 0
    for d in (2, 3, 4):
        _, k, _ = parameters(d)
        for exp in (0, 1, 3, 6, 9):
            r = Fraction(1, 3 * k * 4 ** exp)
            for z in (1, 2, 3, 4, 5):
                center = tuple(Fraction(z + i, 10 + d) for i in range(d))
                intervals = cover_ball(center, r)
                assert 1 <= len(intervals) <= d + 1
                assert all(Fraction(0) <= a < b <= Fraction(1) for a, b in intervals)
                assert all(b <= c for (_, b), (c, _) in zip(intervals, intervals[1:]))
                rational_examples += 1
    print(f"Exact rational ball routing: {rational_examples} additional examples passed.")


/-! Arithmetic and combinatorial core of the Arrwwid construction.
Uses only Lean 4.36.0's Init. Continuous/measure-theoretic and topological
arguments are deliberately not encoded as additional axioms. -/
set_option maxHeartbeats 1000000
namespace Arrwwid

def phasePoint (l p residue : Int) : Int := l + (residue - l) % p

theorem phasePoint_window (l p r : Int) (hp : 0 < p) :
    l ≤ phasePoint l p r ∧ phasePoint l p r < l + p := by
  have lo := Int.emod_nonneg (r - l) (show p ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos (r - l) hp
  unfold phasePoint
  omega

theorem phasePoint_residue (l p r : Int) : phasePoint l p r % p = r % p := by
  unfold phasePoint
  calc
    (l + (r - l) % p) % p = (l + (r - l)) % p := by
      rw [Int.add_emod l ((r - l) % p) p, Int.emod_emod, Int.add_emod l (r-l) p]
    _ = r % p := congrArg (fun z : Int => z % p) (by omega)

theorem same_residue_near (p a b : Int)
    (hnear : -p < a - b ∧ a - b < p) (hc : a % p = b % p) : a = b := by
  by_cases hab : b ≤ a
  · have ha := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc
    rw [Int.emod_eq_of_lt (show 0 ≤ a - b by omega) hnear.2] at ha
    omega
  · have ha := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc.symm
    rw [Int.emod_eq_of_lt (show 0 ≤ b - a by omega)
      (show b - a < p by omega)] at ha
    omega

theorem phasePoint_least (l p r z : Int) (hp : 0 < p)
    (hz : l ≤ z) (hr : z % p = r % p) : phasePoint l p r ≤ z := by
  by_cases hz' : phasePoint l p r ≤ z
  · exact hz'
  · have w := phasePoint_window l p r hp
    have heq : phasePoint l p r % p = z % p :=
      (phasePoint_residue l p r).trans hr.symm
    have h := same_residue_near p (phasePoint l p r) z ⟨by omega, by omega⟩ heq
    omega

def cutOne (a len p code : Int) : Int := phasePoint (a + (len + 3) / 4) p (2 * code + 1)
def cutTwo (a len p code : Int) : Int := phasePoint (a + (2 * len + 2) / 3) p (2 * code + 1)

theorem cut_bands (a len p code : Int) (hp : 0 < p) (hlen : 12 * p < len) :
    len ≤ 4 * (cutOne a len p code - a) ∧
    3 * (cutOne a len p code - a) ≤ len ∧
    2 * len ≤ 3 * (cutTwo a len p code - a) ∧
    4 * (cutTwo a len p code - a) ≤ 3 * len := by
  have w₁ := phasePoint_window (a + (len + 3) / 4) p (2 * code + 1) hp
  have w₂ := phasePoint_window (a + (2 * len + 2) / 3) p (2 * code + 1) hp
  change a + (len + 3) / 4 ≤ cutOne a len p code ∧
    cutOne a len p code < a + (len + 3) / 4 + p at w₁
  change a + (2 * len + 2) / 3 ≤ cutTwo a len p code ∧
    cutTwo a len p code < a + (2 * len + 2) / 3 + p at w₂
  omega

theorem cut_phases (a len p code : Int) :
    cutOne a len p code % p = (2 * code + 1) % p ∧
    cutTwo a len p code % p = (2 * code + 1) % p := by
  exact ⟨phasePoint_residue _ _ _, phasePoint_residue _ _ _⟩

theorem odd_of_phase (x p c : Int) (h : x % (2 * p) = (2 * c + 1) % (2 * p)) :
    x % 2 = 1 := by
  have hd : (2 : Int) ∣ 2 * p := ⟨p, rfl⟩
  have h' := congrArg (fun v : Int => v % 2) h
  change x % (2 * p) % 2 = (2 * c + 1) % (2 * p) % 2 at h'
  rw [Int.emod_emod_of_dvd _ hd, Int.emod_emod_of_dvd _ hd] at h'
  omega

theorem fresh_from_coarser (x t p c : Int)
    (h : x % (2 * p) = (2 * c + 1) % (2 * p)) : x ≠ 4 * t := by
  have ho := odd_of_phase x p c h
  omega

theorem codes_of_same_cut (x p c₁ c₂ : Int)
    (h₁ : 0 ≤ c₁ ∧ c₁ < p) (h₂ : 0 ≤ c₂ ∧ c₂ < p)
    (hx₁ : x % (2*p) = (2*c₁+1) % (2*p))
    (hx₂ : x % (2*p) = (2*c₂+1) % (2*p)) : c₁ = c₂ := by
  rw [Int.emod_eq_of_lt (show 0 ≤ 2*c₁+1 by omega)
       (show 2*c₁+1 < 2*p by omega)] at hx₁
  rw [Int.emod_eq_of_lt (show 0 ≤ 2*c₂+1 by omega)
       (show 2*c₂+1 < 2*p by omega)] at hx₂
  omega

theorem color_distinguishes (a b : Int)
    (hnear : -17 ≤ a-b ∧ a-b ≤ 17) (hne : a ≠ b) : a % 32 ≠ b % 32 := by
  intro h
  exact hne (same_residue_near 32 a b ⟨by omega, by omega⟩ h)

theorem floor_color_period (q q' p : Int) (hp : 0 < p)
    (h : q % (96 * p) = q' % (96 * p)) :
    (q / (3 * p)) % 32 = (q' / (3 * p)) % 32 := by
  have hp' : 3*p ≠ 0 := by omega
  have hd (x : Int) : (x / (3*p)) % 32 = (x % (96*p) / (3*p)) % 32 := by
    have hx := Int.emod_add_mul_ediv x (96*p)
    have ha : 96*p = (3*p)*32 := by
      calc
        96*p = (32*3)*p := by rfl
        _ = 32*(3*p) := Int.mul_assoc _ _ _
        _ = (3*p)*32 := Int.mul_comm _ _
    have hx' : x % (96*p) + (3*p)*(32*(x/(96*p))) = x := by
      rw [← Int.mul_assoc (3*p) 32 (x/(96*p)), ← ha]
      exact hx
    calc
      (x / (3*p)) % 32 =
          ((x % (96*p) + (3*p)*(32*(x/(96*p))))/(3*p)) % 32 :=
        congrArg (fun z : Int => (z/(3*p)) % 32) hx'.symm
      _ = (x % (96*p) / (3*p)) % 32 := by
        rw [Int.add_mul_ediv_left _ _ hp', Int.add_mul_emod_self_left]
  rw [hd q, hd q', h]

theorem slab_widths (s len u v : Int) (_hs : 0 < s) (hlen : s < len)
    (h₁ : len ≤ 4*u ∧ 3*u ≤ len) (h₂ : 2*len ≤ 3*v ∧ 4*v ≤ 3*len) :
    (s < 4*u ∧ s < 4*(v-u) ∧ s < 4*(len-v)) ∧
    (2*u ≤ len ∧ 2*(v-u) ≤ len ∧ 2*(len-v) ≤ len) := by
  omega

theorem two_splits_suffice (s initial first second : Int)
    (h : initial ≤ 4*s) (h₁ : 2*first ≤ initial) (h₂ : 2*second ≤ first) :
    second ≤ s := by omega

structure Box (α : Type) (d : Nat) where
  lo : Fin d → α
  hi : Fin d → α

def boxCorner {α : Type} {d : Nat} (b : Box α d) (orient : Fin d → Bool) : Fin d → α :=
  fun i => if orient i then b.hi i else b.lo i

def flipAll {d : Nat} (orient : Fin d → Bool) : Fin d → Bool := fun i => !(orient i)

def flipTransverse {d : Nat} (j : Fin d) (orient : Fin d → Bool) : Fin d → Bool :=
  fun i => if i = j then orient i else !(orient i)

def slabBox {α : Type} {d : Nat} (b : Box α d) (j : Fin d) (l r : α) : Box α d :=
  ⟨fun i => if i = j then l else b.lo i, fun i => if i = j then r else b.hi i⟩

/-- Forward visitation: low, middle, high. -/
theorem gates_forward {α : Type} {d : Nat} (b : Box α d) (j : Fin d) (x y : α)
    (o : Fin d → Bool) (hj : o j = false) :
    let L := slabBox b j (b.lo j) x
    let M := slabBox b j x y
    let R := slabBox b j y (b.hi j)
    boxCorner L o = boxCorner b o ∧
    boxCorner L (flipAll o) = boxCorner M (flipTransverse j o) ∧
    boxCorner M (flipAll (flipTransverse j o)) = boxCorner R o ∧
    boxCorner R (flipAll o) = boxCorner b (flipAll o) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> by_cases hi : i = j
  all_goals first
    | subst i; simp [boxCorner, slabBox, flipAll, flipTransverse, hj]
    | cases ho : o i <;> simp [boxCorner, slabBox, flipAll, flipTransverse, hi, ho]

/-- Reverse visitation: high, middle, low. -/
theorem gates_reverse {α : Type} {d : Nat} (b : Box α d) (j : Fin d) (x y : α)
    (o : Fin d → Bool) (hj : o j = true) :
    let L := slabBox b j (b.lo j) x
    let M := slabBox b j x y
    let R := slabBox b j y (b.hi j)
    boxCorner R o = boxCorner b o ∧
    boxCorner R (flipAll o) = boxCorner M (flipTransverse j o) ∧
    boxCorner M (flipAll (flipTransverse j o)) = boxCorner L o ∧
    boxCorner L (flipAll o) = boxCorner b (flipAll o) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> by_cases hi : i = j
  all_goals first
    | subst i; simp [boxCorner, slabBox, flipAll, flipTransverse, hj]
    | cases ho : o i <;> simp [boxCorner, slabBox, flipAll, flipTransverse, hi, ho]

def mark (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- Number of closed slabs hit is bounded by one plus the number of cut
coordinates hit, for a nonempty projected interval. -/
theorem interval_crossings (a b l x y r : Int)
    (hxy : x ≤ y) :
    mark (a ≤ x ∧ l ≤ b) + mark (a ≤ y ∧ x ≤ b) + mark (a ≤ r ∧ y ≤ b) ≤
    1 + mark (a ≤ x ∧ x ≤ b) + mark (a ≤ y ∧ y ≤ b) := by
  unfold mark
  split <;> split <;> split <;> split <;> split <;> omega

inductive Partition where
  | leaf : Bool → Partition
  | split : Partition → Partition → Partition → Bool → Bool → Partition

def hitLeaves : Partition → Nat
  | .leaf b => b.toNat
  | .split l m r _ _ => hitLeaves l + hitLeaves m + hitLeaves r

def hitFaces : Partition → Nat
  | .leaf _ => 0
  | .split l m r u v => hitFaces l + hitFaces m + hitFaces r + u.toNat + v.toNat

def validPartition : Partition → Prop
  | .leaf _ => True
  | .split l m r u v => validPartition l ∧ validPartition m ∧ validPartition r ∧
      mark (0 < hitLeaves l) + mark (0 < hitLeaves m) + mark (0 < hitLeaves r)
        ≤ 1 + u.toNat + v.toNat

theorem leaves_count (T : Partition) (hv : validPartition T) :
    hitLeaves T ≤ mark (0 < hitLeaves T) + hitFaces T := by
  induction T with
  | leaf b => cases b <;> decide
  | split l m r u v hl hm hr =>
    rcases hv with ⟨vl, vm, vr, bound⟩
    have il := hl vl
    have im := hm vm
    have ir := hr vr
    change hitLeaves l + hitLeaves m + hitLeaves r ≤
      mark (0 < hitLeaves l + hitLeaves m + hitLeaves r) +
      (hitFaces l + hitFaces m + hitFaces r + u.toNat + v.toNat)
    by_cases hpos : 0 < hitLeaves l + hitLeaves m + hitLeaves r
    · simp [mark, hpos]
      omega
    · omega

theorem at_most_d_plus_one (T : Partition) (d : Nat)
    (hv : validPartition T) (hf : hitFaces T ≤ d) : hitLeaves T ≤ d + 1 := by
  have h := leaves_count T hv
  unfold mark at h
  split at h <;> omega

/-- Finite pigeonhole: needed visits cannot all use different fragments. -/
theorem fin_pigeonhole (n : Nat) (f : Fin (n+1) → Fin n) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  induction n with
  | zero => exact (f ⟨0, by decide⟩).elim0
  | succ n ih =>
    let top := Fin.last (n+1)
    let p := (f top).val
    by_cases h : ∃ i : Fin (n+1), (f i.castSucc).val = p
    · rcases h with ⟨i, hi⟩
      refine ⟨i.castSucc, top, ?_, Fin.eq_of_val_eq hi⟩
      intro e
      have v := congrArg Fin.val e
      change i.val = n+1 at v
      omega
    · have away (i : Fin (n+1)) : (f i.castSucc).val ≠ p := by
        intro eq
        exact h ⟨i, eq⟩
      let drop (i : Fin (n+1)) : Nat :=
        if (f i.castSucc).val < p then (f i.castSucc).val else (f i.castSucc).val - 1
      have hp : p < n+1 := (f top).isLt
      have dropLt (i : Fin (n+1)) : drop i < n := by
        have hi := (f i.castSucc).isLt
        have hn := away i
        change (if (f i.castSucc).val < p then (f i.castSucc).val
          else (f i.castSucc).val - 1) < n
        split <;> omega
      let g (i : Fin (n+1)) : Fin n := ⟨drop i, dropLt i⟩
      rcases ih g with ⟨i, j, hij, he⟩
      have de : drop i = drop j := congrArg Fin.val he
      have ni := away i
      have nj := away j
      have ee : (f i.castSucc).val = (f j.castSucc).val := by
        change (if (f i.castSucc).val < p then (f i.castSucc).val
          else (f i.castSucc).val - 1) = (if (f j.castSucc).val < p then (f j.castSucc).val
          else (f j.castSucc).val - 1) at de
        split at de <;> split at de <;> omega
      refine ⟨i.castSucc, j.castSucc, ?_, Fin.eq_of_val_eq ee⟩
      intro e
      have vv := congrArg (fun t : Fin (n+2) => t.val) e
      exact hij (Fin.eq_of_val_eq vv)

theorem phasePoint_translation (l p r shift : Int) (hs : shift % p = 0) :
    phasePoint (l+shift) p r = phasePoint l p r + shift := by
  have he : (r-l) % p = (r-(l+shift)) % p :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
      rw [show (r-l)-(r-(l+shift)) = shift by omega, hs])
  unfold phasePoint
  rw [← he]
  omega

/-- Distinct transverse lower corners separated by over a quarter scale and
within four scales plus a tiny grid gap have unequal phase digits. -/
theorem transverse_colors (a b s t : Int) (hs : 0 < s) (ht : 4*t < s)
    (hsep : s < 4*(b-a)) (hnear : b-a ≤ 4*s + t) :
    (4*a/s) % 32 ≠ (4*b/s) % 32 := by
  let A := 4*a/s
  let B := 4*b/s
  change A % 32 ≠ B % 32
  have ha : A*s ≤ 4*a := (Int.le_ediv_iff_mul_le hs).mp (Int.le_refl A)
  have hb : B*s ≤ 4*b := (Int.le_ediv_iff_mul_le hs).mp (Int.le_refl B)
  have hac : 4*a < (A+1)*s := (Int.ediv_lt_iff_lt_mul hs).mp (show 4*a/s < A+1 by
    change A < A+1; omega)
  have hbc : 4*b < (B+1)*s := (Int.ediv_lt_iff_lt_mul hs).mp (show 4*b/s < B+1 by
    change B < B+1; omega)
  rw [Int.add_mul, Int.one_mul] at hac hbc
  have hlt : A ≤ B := Int.ediv_le_ediv hs (show 4*a ≤ 4*b by omega)
  have hne : A ≠ B := by
    intro eq
    rw [← eq] at hbc
    omega
  have hAB : B ≤ A+17 := by
    by_cases h : B ≤ A+17
    · exact h
    · have hh := Int.mul_le_mul_of_nonneg_right (show A+18 ≤ B by omega)
        (show 0 ≤ s by omega)
      rw [Int.add_mul] at hh
      omega
  exact color_distinguishes A B ⟨by omega, by omega⟩ hne

def phaseCode : List Int → Int
  | [] => 0
  | v :: tail => v + 32 * phaseCode tail

def validDigits : List Int → Prop
  | [] => True
  | v :: tail => (0 ≤ v ∧ v < 32) ∧ validDigits tail

theorem code_range (xs : List Int) (hx : validDigits xs) :
    0 ≤ phaseCode xs ∧ phaseCode xs < (32 : Int)^xs.length := by
  induction xs with
  | nil => decide
  | cons x ys ih =>
    have hh := ih hx.2
    have xx := hx.1
    change 0 ≤ x + 32*phaseCode ys ∧ x+32*phaseCode ys < (32 : Int)^(ys.length+1)
    rw [Int.pow_succ, Int.mul_comm ((32 : Int)^ys.length) 32]
    omega

theorem same_code_same_digits (xs ys : List Int)
    (hx : validDigits xs) (hy : validDigits ys) (hl : xs.length = ys.length)
    (he : phaseCode xs = phaseCode ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h : 0 = ys.length + 1 := hl
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h : xs.length + 1 = 0 := hl
      omega
    | cons y ys =>
      have hlen : xs.length = ys.length := Nat.succ.inj hl
      change x+32*phaseCode xs = y+32*phaseCode ys at he
      have hm := congrArg (fun n : Int => n % 32) he
      change (x+32*phaseCode xs)%32 = (y+32*phaseCode ys)%32 at hm
      rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt hx.1.1 hx.1.2, Int.emod_eq_of_lt hy.1.1 hy.1.2] at hm
      have ht : phaseCode xs = phaseCode ys := by omega
      rw [hm, ih ys hx.2 hy.2 hlen ht]

theorem lattice_unique_coordinate (m a b u v : Int)
    (hnear : -m < a-b ∧ a-b < m) (ha : a = u*m) (hb : b = v*m) : a = b := by
  have ea : a % m = 0 := Int.emod_eq_zero_of_dvd ⟨u, by rw [ha, Int.mul_comm]⟩
  have eb : b % m = 0 := Int.emod_eq_zero_of_dvd ⟨v, by rw [hb, Int.mul_comm]⟩
  exact same_residue_near m a b hnear (ea.trans eb.symm)

theorem injective_axis_count (n d : Nat) (axis : Fin n → Fin d)
    (inj : ∀ i j, axis i = axis j → i = j) : n ≤ d := by
  by_cases h : n ≤ d
  · exact h
  · have cast (i : Fin (d+1)) : i.val < n := by have hi := i.isLt; omega
    rcases fin_pigeonhole d (fun i => axis (i.castLT (cast i))) with ⟨i,j,ne,eq⟩
    have hp := inj (i.castLT (cast i)) (j.castLT (cast j)) eq
    exact False.elim (ne (Fin.eq_of_val_eq (congrArg (fun z : Fin n => z.val) hp)))

theorem at_most_d_plus_one_axes (T : Partition) (d : Nat) (hv : validPartition T)
    (axis : Fin (hitFaces T) → Fin d) (inj : ∀ i j, axis i = axis j → i = j) :
    hitLeaves T ≤ d+1 :=
  at_most_d_plus_one T d hv (injective_axis_count _ _ axis inj)

/-- The discrete shared-fragment step in the separated-visits lower bound. -/
theorem gap_bridge (k : Nat) (times : Fin (k+1) → Int) (use : Fin (k+1) → Fin k)
    (l r : Fin k → Int)
    (in_order : ∀ i j, i.val < j.val → times i < times j)
    (covered : ∀ i, l (use i) ≤ times i ∧ times i ≤ r (use i)) :
    ∃ i j, i.val < j.val ∧ times i < times j ∧
      ∀ t, times i ≤ t → t ≤ times j → l (use i) ≤ t ∧ t ≤ r (use i) := by
  rcases fin_pigeonhole k use with ⟨i,j,ne,eq⟩
  by_cases h : i.val < j.val
  · refine ⟨i,j,h,in_order i j h,?_⟩
    intro t a b
    have left := (covered i).1
    have right := (covered j).2
    rw [← eq] at right
    omega
  · have nval : i.val ≠ j.val := fun q => ne (Fin.eq_of_val_eq q)
    have h' : j.val < i.val := by omega
    refine ⟨j,i,h',in_order j i h',?_⟩
    intro t a b
    have left := (covered j).1
    have right := (covered i).2
    rw [eq] at right
    omega

end Arrwwid

#print axioms Arrwwid.phasePoint_least
#print axioms Arrwwid.cut_bands
#print axioms Arrwwid.cut_phases
#print axioms Arrwwid.fresh_from_coarser
#print axioms Arrwwid.codes_of_same_cut
#print axioms Arrwwid.color_distinguishes
#print axioms Arrwwid.floor_color_period
#print axioms Arrwwid.slab_widths
#print axioms Arrwwid.two_splits_suffice
#print axioms Arrwwid.gates_forward
#print axioms Arrwwid.gates_reverse
#print axioms Arrwwid.interval_crossings
#print axioms Arrwwid.at_most_d_plus_one
#print axioms Arrwwid.fin_pigeonhole

#print axioms Arrwwid.phasePoint_translation
#print axioms Arrwwid.transverse_colors
#print axioms Arrwwid.code_range
#print axioms Arrwwid.same_code_same_digits
#print axioms Arrwwid.lattice_unique_coordinate
#print axioms Arrwwid.at_most_d_plus_one_axes
#print axioms Arrwwid.gap_bridge

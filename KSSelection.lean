import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The scalar selection step in Nilsson's Kwapień–Schütt separation.
The sample space is the full function type, with counting measure normalized by its
cardinality. Fixing a coordinate leaves a uniform tuple on the complementary coordinates.
-/

open scoped BigOperators

namespace KSSelection

/-- Uniform expectation on a finite sample space. -/
noncomputable def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card Ω

private theorem avg_le {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    avg (fun _ : Ω => c) = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, hc]

private theorem avg_mul_const {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul]
  ring

private theorem avg_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

private theorem sum_div_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ) :
    (∑ i ∈ s, f i) / r = ∑ i ∈ s, f i / r := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem avg_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, sum_div_real]

/-- Fill coordinate i with j, using the given tuple on the complementary coordinates. -/
def assemble {ι α : Type*} [DecidableEq ι] (i : ι) (j : α)
    (rest : {k : ι // k ≠ i} → α) (k : ι) : α :=
  if h : k = i then j else rest ⟨k, h⟩

@[simp] theorem assemble_self {ι α : Type*} [DecidableEq ι] (i : ι) (j : α)
    (rest : {k : ι // k ≠ i} → α) : assemble i j rest i = j := by
  simp [assemble]

@[simp] theorem assemble_other {ι α : Type*} [DecidableEq ι] (i k : ι) (j : α)
    (rest : {k : ι // k ≠ i} → α) (h : k ≠ i) :
    assemble i j rest k = rest ⟨k, h⟩ := by
  simp [assemble, h]

private def splitCoordinate {ι α : Type*} [DecidableEq ι] (i : ι) :
    (ι → α) ≃ α × ({k : ι // k ≠ i} → α) where
  toFun J := (J i, fun k => J k)
  invFun x := assemble i x.1 x.2
  left_inv J := by
    funext k
    by_cases h : k = i
    · subst k
      simp
    · simp [h]
  right_inv x := by
    rcases x with ⟨j, rest⟩
    apply Prod.ext
    · simp
    · funext k
      simp [k.property]

/-- Disintegrate uniform counting measure by a selected coordinate. Each fiber is
parametrized bijectively by functions on the complementary coordinates. -/
theorem avg_split {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (i : ι) (f : (ι → α) → ℝ) :
    avg f = avg (fun j => avg (fun rest => f (assemble i j rest))) := by
  let e : (ι → α) ≃ α × ({k : ι // k ≠ i} → α) := splitCoordinate i
  have hsum : (∑ J, f J) = ∑ p : α × ({k : ι // k ≠ i} → α), f (e.symm p) :=
    (e.symm.sum_comp f).symm
  unfold avg
  rw [hsum, Fintype.card_congr e, Fintype.card_prod, Fintype.sum_prod_type,
    Nat.cast_mul, ← sum_div_real, div_div, mul_comm (Fintype.card α : ℝ)]; rfl

/-- Each coordinate of a uniform tuple is itself uniform. -/
theorem avg_eval {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [Nonempty α]
    (i : ι) (f : α → ℝ) :
    avg (fun J : ι → α => f (J i)) = avg f := by
  rw [avg_split i]
  simp only [assemble_self, avg_const]

/-- In a fiber fixing the i-th coordinate, every other coordinate still has its original
uniform distribution. In particular this applies to squared normalized row entries. -/
theorem avg_eval_conditioned {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [Nonempty α] (i k : ι) (h : k ≠ i) (j : α) (f : α → ℝ) :
    avg (fun rest => f (assemble i j rest k)) = avg f := by
  simpa only [assemble_other i k j _ h] using
    (avg_eval (⟨k, h⟩ : {k : ι // k ≠ i}) f)

section SquareArray

variable {n : ℕ}

/-- The Euclidean length of a row. -/
noncomputable def rowLength (a : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j, a i j ^ 2)

/-- Division in Lean is total, so a zero row gives zero throughout. -/
noncomputable def normalized (a : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  a i j / rowLength a i

/-- The selected entries' Euclidean length. -/
noncomputable def selectedLength (a : Fin n → Fin n → ℝ) (J : Fin n → Fin n) : ℝ :=
  Real.sqrt (∑ i, a i (J i) ^ 2)

private theorem rowLength_sq (a : Fin n → Fin n → ℝ) (i : Fin n) :
    rowLength a i ^ 2 = ∑ j, a i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (a i j))

private theorem sum_normalized_sq_le_one (a : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ j, normalized a i j ^ 2 ≤ 1 := by
  by_cases h : rowLength a i = 0
  · simp [normalized, h]
  · simp only [normalized, div_pow, ← sum_div_real, ← rowLength_sq]
    rw [div_self (pow_ne_zero _ h)]

private theorem normalized_sq_le_one (a : Fin n → Fin n → ℝ) (i j : Fin n) :
    normalized a i j ^ 2 ≤ 1 :=
  (Finset.single_le_sum (fun k _ => sq_nonneg (normalized a i k)) (Finset.mem_univ j)).trans
    (sum_normalized_sq_le_one a i)

private theorem sum_normalized_mul (a : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ j, normalized a i j * a i j = rowLength a i := by
  calc
    (∑ j, normalized a i j * a i j) = ∑ j, a i j ^ 2 / rowLength a i := by
      apply Finset.sum_congr rfl
      intro j _
      unfold normalized
      ring
    _ = rowLength a i := by
      rw [← sum_div_real, ← rowLength_sq]
      by_cases h : rowLength a i = 0
      · simp [h]
      · field_simp

/-- The off-diagonal conditional second moment, computed directly from the fiber.
The row sum on the right is at most one, including for a zero row. -/
theorem conditional_second_moment [Nonempty (Fin n)] (a : Fin n → Fin n → ℝ)
    (i k j : Fin n) (h : k ≠ i) :
    avg (fun rest => normalized a k (assemble i j rest k) ^ 2) =
      (∑ t, normalized a k t ^ 2) / n := by
  rw [avg_eval_conditioned i k h j (fun t => normalized a k t ^ 2)]
  simp [avg]

private noncomputable def mass (a : Fin n → Fin n → ℝ) (J : Fin n → Fin n) : ℝ :=
  ∑ k, normalized a k (J k) ^ 2

private theorem conditional_mass_le_two [Nonempty (Fin n)] (a : Fin n → Fin n → ℝ)
    (i j : Fin n) : avg (fun rest => mass a (assemble i j rest)) ≤ 2 := by
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ n := by
    have h := Finset.card_le_univ (Finset.univ.erase i)
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hrest :
      (∑ k ∈ Finset.univ.erase i,
        avg (fun rest => normalized a k (assemble i j rest k) ^ 2)) ≤ 1 := by
    calc
      _ ≤ ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) / n := by
        apply Finset.sum_le_sum
        intro k hk
        rw [conditional_second_moment a i k j (Finset.mem_erase.mp hk).1]
        exact div_le_div_of_nonneg_right (sum_normalized_sq_le_one a k) (Nat.cast_nonneg _)
      _ ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        exact (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg n)).trans_eq (div_self hn)
  unfold mass
  rw [avg_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [assemble_self, avg_const]
  linarith [normalized_sq_le_one a i j]

private noncomputable def good (a : Fin n → Fin n → ℝ) (J : Fin n → Fin n) : ℝ :=
  if mass a J ≤ 4 then 1 else 0

private theorem conditional_good_ge_half [Nonempty (Fin n)] (a : Fin n → Fin n → ℝ)
    (i j : Fin n) : 1 / 2 ≤ avg (fun rest => good a (assemble i j rest)) := by
  have markov := avg_le (Ω := {k : Fin n // k ≠ i} → Fin n)
    (f := fun rest => 1 - good a (assemble i j rest))
    (g := fun rest => mass a (assemble i j rest) * (1 / 4)) (by
      intro rest
      unfold good
      split_ifs with h
      · have hm : 0 ≤ mass a (assemble i j rest) :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      · linarith)
  rw [avg_sub, avg_const, avg_mul_const] at markov
  linarith [conditional_mass_le_two a i j]

private theorem normalized_mul_nonneg (a : Fin n → Fin n → ℝ) (i j : Fin n) :
    0 ≤ normalized a i j * a i j := by
  have h : normalized a i j * a i j = a i j ^ 2 / rowLength a i := by
    unfold normalized
    ring
  rw [h]
  exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

private theorem good_weighted_row [Nonempty (Fin n)] (a : Fin n → Fin n → ℝ)
    (i : Fin n) :
    (rowLength a i / n) * (1 / 2) ≤
      avg (fun J => good a J * (normalized a i (J i) * a i (J i))) := by
  rw [avg_split i]
  simp only [assemble_self, avg_mul_const]
  have h := avg_le (Ω := Fin n)
    (f := fun j => (normalized a i j * a i j) * (1 / 2))
    (g := fun j => avg (fun rest => good a (assemble i j rest)) *
      (normalized a i j * a i j)) (fun j => by
        rw [mul_comm (normalized a i j * a i j)]
        exact mul_le_mul_of_nonneg_right (conditional_good_ge_half a i j)
          (normalized_mul_nonneg a i j))
  rw [avg_mul_const] at h
  simpa only [avg, Fintype.card_fin, sum_normalized_mul] using h

private theorem good_weighted_sum_le (a : Fin n → Fin n → ℝ) (J : Fin n → Fin n) :
    good a J * (∑ i, normalized a i (J i) * a i (J i)) ≤ 2 * selectedLength a J := by
  have hv : 0 ≤ selectedLength a J := Real.sqrt_nonneg _
  unfold good
  split_ifs with h
  · rw [one_mul]
    exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => normalized a i (J i)) (fun i => a i (J i))).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt h).trans_eq (by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)])) hv)
  · rw [zero_mul]
    linarith

/-- Scalar selection inequality for independent uniform selectors. The proof also
works for signed arrays, since the row weights used here are products of like signs. -/
theorem scalar_selection (hn : 0 < n) (a : Fin n → Fin n → ℝ) :
    (∑ i, rowLength a i) / n ≤ 4 * avg (selectedLength a) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have lower := Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => good_weighted_row a i)
  rw [← Finset.sum_mul, ← sum_div_real] at lower
  simp only [← avg_sum] at lower
  simp only [← Finset.mul_sum] at lower
  have upper := avg_le (good_weighted_sum_le a)
  simp only [mul_comm (2 : ℝ), avg_mul_const] at upper
  linarith

end SquareArray

#print axioms avg_eval_conditioned
#print axioms conditional_second_moment
#print axioms scalar_selection

end KSSelection

import KSSelection
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic

open scoped BigOperators

namespace KSPaper

open KSSelection (avg rowLength selectedLength scalar_selection)

section Expectation

variable {Ω ι : Type*} [Fintype Ω]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_add (f g : Ω → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_mul (c : ℝ) (f : Ω → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_finset (s : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih, avg_add]

theorem avg_constant [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h : (∑ _ : Ω, c) = (Fintype.card Ω : ℝ) * c := by
    simp [nsmul_eq_mul]
  rw [avg, h]
  field_simp

end Expectation

/-- Average norm of the signed sum, with uniform independent signs. -/
noncomputable def rad {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (z : Fin n → E) : ℝ :=
  avg (fun eps : Fin n → Bool => ‖∑ i, (if eps i then (1 : ℝ) else -1) • z i‖)

/-- The linear KS property at constant C, for independent uniform selectors. -/
def LinearKS (E : Type*) [NormedAddCommGroup E] [Module ℝ E] (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ z : Fin n → Fin n → E,
    avg (fun i => rad (z i)) ≤ C * avg (fun J : Fin n → Fin n => rad (fun i => z i (J i)))

/-- The two quantities on the right of the displayed random-sum comparison. -/
noncomputable def profile {E X : Type*} [NormedAddCommGroup E] {n : ℕ}
    (c : E → X → ℝ) (S : Finset X) (v : Fin n → E) : ℝ :=
  Real.sqrt (∑ i, ‖v i‖ ^ 2) + ∑ x ∈ S, Real.sqrt (∑ i, (c (v i) x) ^ 2)

theorem avg_profile_le {E X : Type*} [NormedAddCommGroup E] {n : ℕ}
    (hn : 0 < n) (c : E → X → ℝ) (S : Finset X) (z : Fin n → Fin n → E) :
    avg (fun i => profile c S (z i)) ≤
      4 * avg (fun J : Fin n → Fin n => profile c S (fun i => z i (J i))) := by
  simp only [profile, avg_add, avg_finset, mul_add, Finset.mul_sum]
  apply add_le_add
  · simpa only [avg, Fintype.card_fin, rowLength, selectedLength] using
      (scalar_selection hn (fun i j => ‖z i j‖))
  · apply Finset.sum_le_sum
    intro x _
    simpa only [avg, Fintype.card_fin, rowLength, selectedLength] using
      (scalar_selection hn (fun i j => c (z i j) x))

/-- The finite-support two-sided random-sum comparison implies linear KS at a
single constant. The comparisons are only required for finite sets containing the
support of every vector in the family. -/
theorem linearKS_of_profile {E X : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c : E → X → ℝ) (U L : ℝ) (hU : 0 ≤ U)
    (finite_support : ∀ z, ∃ S : Finset X, ∀ x ∉ S, c z x = 0)
    (comparison : ∀ {n : ℕ} (v : Fin n → E) (S : Finset X),
      (∀ i x, x ∉ S → c (v i) x = 0) →
      rad v ≤ U * profile c S v ∧ profile c S v ≤ L * rad v) :
    LinearKS E (4 * U * L) := by
  classical
  intro n hn z
  choose T hT using finite_support
  let S := (Finset.univ : Finset (Fin n)).biUnion fun i =>
    (Finset.univ : Finset (Fin n)).biUnion fun j => T (z i j)
  have outside : ∀ i j x, x ∉ S → c (z i j) x = 0 := by
    intro i j x hx
    apply hT
    intro hxT
    exact hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, hxT⟩⟩)
  have rows := avg_mono (fun i =>
    (comparison (z i) S (fun j x h => outside i j x h)).1)
  have selected := avg_mono (fun J : Fin n → Fin n =>
    (comparison (fun i => z i (J i)) S (fun i x h => outside i (J i) x h)).2)
  rw [avg_mul] at rows selected
  calc
    _ ≤ U * avg (fun i => profile c S (z i)) := rows
    _ ≤ U * (4 * avg (fun J : Fin n → Fin n => profile c S (fun i => z i (J i)))) :=
      mul_le_mul_of_nonneg_left (avg_profile_le hn c S z) hU
    _ ≤ U * (4 * (L * avg (fun J : Fin n → Fin n => rad (fun i => z i (J i))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left selected (by norm_num)) hU
    _ = _ := by ring

end KSPaper

#print axioms KSPaper.avg_profile_le
#print axioms KSPaper.linearKS_of_profile

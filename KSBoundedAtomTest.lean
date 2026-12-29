import KSFullSchur

open scoped BigOperators
open Filter Set UniformSpace

namespace KSPaper

variable {M : Type*} [PseudoMetricSpace M] [Nonempty M]

private noncomputable def boundedTestRaw (g : M → ℝ) : Measure₀ M →ₗ[ℝ] ℝ :=
  (Finsupp.lsum ℝ fun x => LinearMap.lsmul ℝ ℝ (g x)).comp (totalMass M).ker.subtype

omit [Nonempty M] in
private theorem boundedTestRaw_bound (g : M → ℝ) (hg : ∀ x, |g x| ≤ 1) (m : Measure₀ M) :
    ‖boundedTestRaw g m‖ ≤ ‖m‖ := by
  change |∑ x ∈ m.val.support, g x * m.val x| ≤ ‖m‖
  calc
    _ ≤ ∑ x ∈ m.val.support, |g x * m.val x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ m.val.support, |m.val x| := by
      exact Finset.sum_le_sum fun x _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hg x)
    _ ≤ _ := tv_le_packingNorm _

private noncomputable def intoCompletion :
    Measure₀ M →ₗ[ℝ] Completion (Measure₀ M) :=
  (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap

private theorem intoCompletion_dense : DenseRange (intoCompletion (M := M)) :=
  Completion.denseRange_coe

private theorem boundedTestRaw_bound_completion (g : M → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (m : Measure₀ M) :
    ‖boundedTestRaw g m‖ ≤ 1 * ‖intoCompletion m‖ := by
  simpa only [intoCompletion, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map, one_mul]
    using boundedTestRaw_bound g hg m

/-- A function bounded by one on the base points defines a contractive
continuous linear test on the packing completion. -/
noncomputable def boundedAtomTest (g : M → ℝ) : Completion (Measure₀ M) →L[ℝ] ℝ :=
  (boundedTestRaw g).extendOfNorm intoCompletion

set_option maxHeartbeats 600000 in
theorem boundedAtomTest_bound (g : M → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (z : Completion (Measure₀ M)) : ‖boundedAtomTest g z‖ ≤ ‖z‖ := by
  have hd : DenseRange (intoCompletion (M := M)) := intoCompletion_dense
  calc
    ‖boundedAtomTest g z‖ ≤ 1 * ‖z‖ :=
      LinearMap.norm_extendOfNorm_apply_le (f := boundedTestRaw g) (e := intoCompletion)
        hd 1 (boundedTestRaw_bound_completion g hg) z
    _ = _ := one_mul _

omit [PseudoMetricSpace M] [Nonempty M] in
private theorem boundedTestRaw_atom (g : M → ℝ) (x o : M) :
    boundedTestRaw g (atom x o) = g x - g o := by
  change (Finsupp.lsum ℝ fun x => LinearMap.lsmul ℝ ℝ (g x))
    (Finsupp.single x 1 - Finsupp.single o 1 : M →₀ ℝ) = _
  rw [map_sub]
  simp [Finsupp.lsum_single, LinearMap.lsmul_apply]

private theorem boundedAtomTest_coe (g : M → ℝ) (hg : ∀ x, |g x| ≤ 1) (m : Measure₀ M) :
    boundedAtomTest g (m : Completion (Measure₀ M)) = boundedTestRaw g m := by
  have hd : DenseRange (intoCompletion (M := M)) := intoCompletion_dense
  have hb : ∃ C : ℝ, ∀ m, ‖boundedTestRaw g m‖ ≤ C * ‖intoCompletion m‖ :=
    ⟨1, boundedTestRaw_bound_completion g hg⟩
  exact LinearMap.extendOfNorm_eq hd hb m

theorem boundedAtomTest_atom (g : M → ℝ) (hg : ∀ x, |g x| ≤ 1) (x o : M) :
    boundedAtomTest g (atom x o : Completion (Measure₀ M)) = g x - g o :=
  (boundedAtomTest_coe g hg (atom x o)).trans (boundedTestRaw_atom g x o)

end KSPaper

#print axioms KSPaper.boundedAtomTest_atom

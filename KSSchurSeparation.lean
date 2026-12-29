import KSAnnuli
import KSL1Transfer

open scoped BigOperators Topology
open Filter Set TopologicalSpace UniformSpace
open KSSelection (avg)

namespace KSPaper

/-- The annular refinement of the same packing space used in the main theorem. -/
noncomputable def schurOrigin : LargeBase := .inl (⟨0, fun _ _ => false⟩ : Base)

noncomputable abbrev SchurTarget := SchurSum schurOrigin

private noncomputable def matrixBase {n : ℕ} (x : MatrixBits n) : LargeBase :=
  .inl (⟨n, x⟩ : Base)

private theorem matrixBase_isometry (n : ℕ) : Isometry (@matrixBase n) :=
  Metric.isometry_inl.comp (base_inclusion_isometry n)

private noncomputable def liftAtom (j : ℕ) (x : LargeBase)
    (hx : ‖atom x schurOrigin‖ ≤ annularRadius j) : annulus schurOrigin j :=
  ⟨(atom x schurOrigin : Completion (Measure₀ LargeBase)), atom_mem_annulus _ _ _ hx⟩

private theorem liftAtom_norm_sub (j : ℕ) (x y : LargeBase)
    (hx : ‖atom x schurOrigin‖ ≤ annularRadius j) (hy : ‖atom y schurOrigin‖ ≤ annularRadius j) :
    ‖lp.single (E := fun i => annulus schurOrigin i) 1 j (liftAtom j x hx) -
      lp.single 1 j (liftAtom j y hy)‖ = ‖atom x y‖ := by
  rw [← lp.single_sub, lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
  change ‖((atom x schurOrigin : Measure₀ LargeBase) : LargeTarget) -
    ((atom y schurOrigin : Measure₀ LargeBase) : LargeTarget)‖ = _
  rw [← Completion.coe_sub, Completion.norm_coe, atom_sub]

theorem schurTarget_metric_witness {n : ℕ} (hn : 0 < n) :
    ∃ F : MatrixBits n → SchurTarget,
      Real.sqrt (1 + Nat.log 2 n) ≤ rowAverage F ∧ selectorAverage F ≤ 2 := by
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun x : MatrixBits n => ‖atom (matrixBase x) schurOrigin‖)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  have h (x : MatrixBits n) : ‖atom (matrixBase x) schurOrigin‖ ≤ annularRadius j := by
    refine (hB (Set.mem_range_self x)).trans (hj.le.trans ?_)
    unfold annularRadius
    rw [pow_succ]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
  let F : MatrixBits n → SchurTarget := fun x => lp.single 1 j (liftAtom j (matrixBase x) (h x))
  refine ⟨F, metric_witness hn F ?_ ?_⟩
  · intro x y he
    simp only [F, liftAtom_norm_sub]
    exact norm_atom_log_lower _ _ hn (((matrixBase_isometry n).dist_eq x y).trans he).ge
  · intro x y he
    simp only [F, liftAtom_norm_sub]
    exact (norm_atom_one (((matrixBase_isometry n).dist_eq x y).trans he)).le

/-- The refined Schur space is separable. -/
instance schurTarget_separable : SeparableSpace SchurTarget :=
  l1_separable

noncomputable example : CompleteSpace SchurTarget := inferInstance

private noncomputable def schurKSConstant : ℝ :=
  4 * (1 + Real.sqrt 20) * ((2 + Real.sqrt 20) * Real.sqrt 3)

theorem schurTarget_linearKS : LinearKS SchurTarget schurKSConstant := by
  apply l1_linearKS
  intro j n hn z
  have h := linearKS_completion (measure₀_linearKS (M := LargeBase)) n hn
    (fun r c => (annulus schurOrigin j).subtypeₗᵢ (z r c))
  simpa only [rad_map, schurKSConstant] using h

theorem schurTarget_linearKSPerm : Permutation.LinearKSPerm SchurTarget schurKSConstant := by
  apply l1_linearKSPerm
  intro j n hn z
  have h := Permutation.large_target_linearKSPerm n hn
    (fun r c => (annulus schurOrigin j).subtypeₗᵢ (z r c))
  simpa only [rad_map, schurKSConstant] using h

/-- A single separable Schur Banach space has both linear KS bounds, and the
binary-matrix witnesses force the same metric growth as in the main theorem. -/
theorem schur_separation :
    HasSchur SchurTarget ∧
    (∃ C, LinearKS SchurTarget C ∧ Permutation.LinearKSPerm SchurTarget C) ∧
    (¬ ∃ D, MetricKS SchurTarget D) ∧
    ∀ n : ℕ, 0 < n → Even n → ∃ F : MatrixBits n → SchurTarget,
      Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage F ∧
      selectorAverage F ≤ 2 := by
  refine ⟨schurSum_hasSchur schurOrigin, ⟨_, schurTarget_linearKS, schurTarget_linearKSPerm⟩,
    not_metricKS_of_witnesses (fun _ hn _ => schurTarget_metric_witness hn), ?_⟩
  intro n hn _
  obtain ⟨F, hF, hs⟩ := schurTarget_metric_witness hn
  have h := Real.sqrt_le_sqrt (log_le_log2_steps n)
  rw [Real.sqrt_mul (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] at h
  exact ⟨F, h.trans (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)), hs⟩

end KSPaper

#print axioms KSPaper.schur_separation

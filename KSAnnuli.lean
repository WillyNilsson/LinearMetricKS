import KSSchur
import KSPermutationLinear
import Mathlib.Analysis.Normed.Operator.Extend

open scoped BigOperators
open Filter Set UniformSpace

namespace KSPaper

variable {M : Type*} [PseudoMetricSpace M] [Nonempty M]

/-- The basis atoms in the j-th annulus are bounded by this radius. -/
noncomputable def annularRadius (j : ℕ) : ℝ := 2 ^ (j + 1)

private theorem annularRadius_pos (j : ℕ) : 0 < annularRadius j := by
  unfold annularRadius
  positivity

private noncomputable def rawGenerators (o : M) (j : ℕ) : Set (Measure₀ M) :=
  (fun x => atom x o) '' {x | ‖atom x o‖ ≤ annularRadius j}

private noncomputable def rawAnnulus (o : M) (j : ℕ) : Submodule ℝ (Measure₀ M) :=
  Submodule.span ℝ (rawGenerators o j)

private noncomputable def annularSpan (o : M) (j : ℕ) : Submodule ℝ (Completion (Measure₀ M)) :=
  (rawAnnulus o j).map (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap

/-- The closed span of the basis atoms in the annulus. -/
noncomputable def annulus (o : M) (j : ℕ) : Submodule ℝ (Completion (Measure₀ M)) :=
  (annularSpan o j).topologicalClosure

theorem annulus_eq_closed_span (o : M) (j : ℕ) :
    annulus o j =
      (Submodule.span ℝ
        ((fun x : M => (atom x o : Completion (Measure₀ M))) ''
          {x | ‖atom x o‖ ≤ annularRadius j})).topologicalClosure := by
  unfold annulus annularSpan rawAnnulus
  rw [Submodule.map_span]
  congr 2
  exact Set.image_image _ _ _

instance annulus_complete (o : M) (j : ℕ) : CompleteSpace (annulus o j) :=
  (annularSpan o j).isClosed_topologicalClosure.completeSpace_coe

theorem atom_mem_annulus (o x : M) (j : ℕ) (hx : ‖atom x o‖ ≤ annularRadius j) :
    (atom x o : Completion (Measure₀ M)) ∈ annulus o j := by
  apply (annularSpan o j).le_topologicalClosure
  exact ⟨atom x o, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩

omit [PseudoMetricSpace M] [Nonempty M] in
private theorem atom_self_eq_zero (o : M) : atom o o = 0 := by
  apply Subtype.ext
  exact sub_self _

private theorem rawAnnulus_support (o : M) (j : ℕ) (m : Measure₀ M)
    (hm : m ∈ rawAnnulus o j) (x : M) (hx : x ∈ m.val.support) :
    ‖atom x o‖ ≤ annularRadius j := by
  classical
  by_contra hn
  have hxo : x ≠ o := by
    rintro rfl
    simp only [atom_self_eq_zero, norm_zero] at hn
    exact hn (annularRadius_pos j).le
  let c : Measure₀ M →ₗ[ℝ] ℝ := (Finsupp.lapply x).comp (totalMass M).ker.subtype
  have hker : rawAnnulus o j ≤ c.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    have hxy : x ≠ y := by rintro rfl; exact hn hy
    change (Finsupp.single y 1 - Finsupp.single o 1 : M →₀ ℝ) x = 0
    simp [hxy.symm, hxo.symm]
  exact (Finsupp.mem_support_iff.mp hx) (hker hm)

private theorem norm_le_tv_on_rawAnnulus (o : M) (j : ℕ) (m : Measure₀ M)
    (hm : m ∈ rawAnnulus o j) : ‖m‖ ≤ annularRadius j * tv m.val := by
  calc
    ‖m‖ = ‖∑ x ∈ m.val.support, m.val x • atom x o‖ :=
      congrArg norm (atom_decomposition m o).symm
    _ ≤ ∑ x ∈ m.val.support, ‖m.val x • atom x o‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ m.val.support, annularRadius j * |m.val x| := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_smul, Real.norm_eq_abs, mul_comm (annularRadius j)]
      exact mul_le_mul_of_nonneg_left (rawAnnulus_support o j m hm x hx) (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; rfl

omit [PseudoMetricSpace M] [Nonempty M] in
private theorem hasSum_rawCoeff (m : Measure₀ M) :
    HasSum (fun x => ‖m.val x‖) (tv m.val) := by
  simp only [Real.norm_eq_abs, tv, Finsupp.sum]
  exact hasSum_sum_of_ne_finset_zero (fun x hx => by
    rw [Finsupp.notMem_support_iff.mp hx, abs_zero])

private noncomputable def rawCoeffsLinear :
    Measure₀ M →ₗ[ℝ] lp (fun _ : M => ℝ) 1 where
  toFun m := ⟨fun x => m.val x, memℓp_gen (by simpa using (hasSum_rawCoeff m).summable)⟩
  map_add' m n := by ext x; rfl
  map_smul' c m := by ext x; rfl

private theorem rawCoeffs_norm (m : Measure₀ M) :
    ‖rawCoeffsLinear m‖ = tv m.val :=
  (l1_hasSum_norm (rawCoeffsLinear m)).unique (hasSum_rawCoeff m)

private theorem rawCoeffs_bound (m : Measure₀ M) :
    ‖rawCoeffsLinear m‖ ≤ 1 * ‖(Completion.toComplₗᵢ (𝕜 := ℝ)) m‖ := by
  rw [rawCoeffs_norm, LinearIsometry.norm_map, one_mul]
  exact tv_le_packingNorm _

/-- The coefficient map into scalar ℓ₁ extends by continuity to the packing
completion. The annular lower bound will make its restriction bounded below. -/
noncomputable def completedCoeffs :
    Completion (Measure₀ M) →L[ℝ] lp (fun _ : M => ℝ) 1 :=
  rawCoeffsLinear.extendOfNorm (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap

private theorem completedCoeffs_coe (m : Measure₀ M) :
    completedCoeffs (m : Completion (Measure₀ M)) = rawCoeffsLinear m := by
  let e : Measure₀ M →ₗ[ℝ] Completion (Measure₀ M) :=
    (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap
  have hd : DenseRange e := Completion.denseRange_coe
  have hb : ∃ C : ℝ, ∀ x, ‖rawCoeffsLinear x‖ ≤ C * ‖e x‖ := ⟨1, rawCoeffs_bound⟩
  exact LinearMap.extendOfNorm_eq hd hb m

theorem annulus_norm_le (o : M) (j : ℕ) (w : annulus o j) :
    ‖w‖ ≤ annularRadius j * ‖completedCoeffs w.val‖ := by
  have hclosed : IsClosed {z : Completion (Measure₀ M) |
      ‖z‖ ≤ annularRadius j * ‖completedCoeffs z‖} :=
    isClosed_le continuous_norm (continuous_const.mul completedCoeffs.continuous.norm)
  apply closure_minimal _ hclosed w.property
  rintro _ ⟨m, hm, rfl⟩
  change ‖(m : Completion (Measure₀ M))‖ ≤ annularRadius j * ‖completedCoeffs (m : Completion (Measure₀ M))‖
  rw [Completion.norm_coe, completedCoeffs_coe, rawCoeffs_norm]
  exact norm_le_tv_on_rawAnnulus o j m hm

theorem annulus_hasSchur (o : M) (j : ℕ) : HasSchur (annulus o j) :=
  (hasSchur_scalar_l1 M).of_bounded_below
    (completedCoeffs.comp (annulus o j).subtypeL) (annularRadius j) (annulus_norm_le o j)

/-- The annular ℓ₁-sum in the Schur refinement. -/
noncomputable abbrev SchurSum (o : M) := lp (fun j : ℕ => annulus o j) 1

theorem schurSum_hasSchur (o : M) : HasSchur (SchurSum o) :=
  hasSchur_l1 (annulus_hasSchur o)

end KSPaper

#print axioms KSPaper.annulus_hasSchur
#print axioms KSPaper.schurSum_hasSchur

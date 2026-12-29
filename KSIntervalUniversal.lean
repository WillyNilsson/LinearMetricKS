import KSIntervalFinite
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.PartitionOfUnity

open scoped BigOperators Topology
open Set Filter TopologicalSpace

namespace KSPaper

local instance : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet

private theorem weighted_dist_le {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) {R : ℝ}
    (h : ∀ i ∈ s, dist (a i) (b i) ≤ R) :
    dist (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * b i) ≤ R := by
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ s, (w i * a i - w i * b i)| ≤ ∑ i ∈ s, |w i * a i - w i * b i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i * R := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = R := by rw [← Finset.sum_mul, hs, one_mul]

/-- A common partition of unity extends every Cantor-space function to the
unit interval. Positive weights only use samples within twice the distance
to the Cantor set. The same weights preserve pairwise supremum distances. -/
private theorem cantor_extension : ∃ E : C(cantorSet, ℝ) → IntervalAmbient, Isometry E := by
  classical
  let D := ↥(cantorSetᶜ : Set ℝ)
  have hne : cantorSet.Nonempty := ⟨0, zero_mem_cantorSet⟩
  have hp (x : D) : 0 < Metric.infDist x.val cantorSet :=
    (isClosed_cantorSet.notMem_iff_infDist_pos hne).mp x.property
  let U (p : cantorSet) : Set D :=
    {x | dist x.val p.val < 2 * Metric.infDist x.val cantorSet}
  have ho (p : cantorSet) : IsOpen (U p) :=
    isOpen_lt (continuous_subtype_val.dist continuous_const)
      (continuous_const.mul (show Continuous (fun x : D => Metric.infDist x.val cantorSet) from
        (Metric.continuous_infDist_pt cantorSet).comp continuous_subtype_val))
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho (by
    intro x _
    obtain ⟨p, hpc, he⟩ := isCompact_cantorSet.exists_infDist_eq_dist hne x.val
    refine mem_iUnion.mpr ⟨⟨p, hpc⟩, ?_⟩
    change dist x.val p < 2 * Metric.infDist x.val cantorSet
    rw [← he, two_mul]
    exact lt_add_of_pos_right _ (hp x))
  let off (f : C(cantorSet, ℝ)) (x : D) : ℝ := ∑ᶠ p, ρ p x • f p
  have hoff (f : C(cantorSet, ℝ)) : Continuous (off f) :=
    ρ.continuous_finsum_smul (fun _ _ _ => continuousAt_const)
  have hoff_eq (f : C(cantorSet, ℝ)) (x : D) :
      off f x = ∑ p ∈ ρ.finsupport x, ρ p x * f p := by
    simpa only [off, smul_eq_mul] using (ρ.sum_finsupport_smul_eq_finsum (x₀ := x) (fun p _ => f p)).symm
  have hnear (x : D) (p : cantorSet) (h : p ∈ ρ.finsupport x) (q : cantorSet) :
      dist p.val q.val ≤ 3 * dist x.val q.val := by
    have hmem := hρ p (subset_closure (ρ.mem_finsupport x |>.mp h))
    change dist x.val p.val < 2 * Metric.infDist x.val cantorSet at hmem
    have hd := Metric.infDist_le_dist_of_mem (x := x.val) q.property
    have ht := dist_triangle p.val x.val q.val
    rw [dist_comm p.val x.val] at ht
    linarith
  let ext (f : C(cantorSet, ℝ)) (x : ℝ) : ℝ :=
    if hx : x ∈ cantorSet then f ⟨x, hx⟩ else off f ⟨x, hx⟩
  have hcont (f : C(cantorSet, ℝ)) : Continuous (ext f) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ cantorSet
    · let q : cantorSet := ⟨x, hx⟩
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp (f.continuousAt (x := q)) ε hε
      refine ⟨δ / 4, by positivity, ?_⟩
      intro y hy
      change dist (ext f y) (ext f x) < ε
      rw [show ext f x = f q by simp [ext, hx, q]]
      by_cases hyc : y ∈ cantorSet
      · rw [show ext f y = f ⟨y, hyc⟩ by simp [ext, hyc]]
        exact hsmall (show dist y x < δ by linarith)
      · let z : D := ⟨y, hyc⟩
        have hs := ρ.sum_finsupport (mem_univ z)
        have hsupport (p : cantorSet) (hp : p ∈ ρ.finsupport z) : dist (f p) (f q) < ε := by
          apply hsmall
          change dist p.val x < δ
          have hh := hnear z p hp q
          change dist p.val x ≤ 3 * dist y x at hh
          linarith
        have hsne : (ρ.finsupport z).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          simp [h] at hs
        let m := (ρ.finsupport z).sup' hsne (fun p => dist (f p) (f q))
        have hm : m < ε := (Finset.sup'_lt_iff _).mpr hsupport
        have hsum : ∑ p ∈ ρ.finsupport z, ρ p z * f q = f q := by
          rw [← Finset.sum_mul, hs, one_mul]
        rw [show ext f y = off f z by simp [ext, hyc, z], hoff_eq, ← hsum]
        exact (weighted_dist_le _ _ _ _ (fun p _ => ρ.nonneg p z) hs
          (fun p hp => Finset.le_sup' (fun p => dist (f p) (f q)) hp)).trans_lt hm
    · have hwithin : ContinuousWithinAt (ext f) (cantorSetᶜ) x := by
        have hrestrict : (cantorSetᶜ : Set ℝ).domRestrict (ext f) = off f := by
          funext z
          change ext f z.val = off f z
          exact dite_eq_right z.property
        rw [continuousWithinAt_iff_continuousAt_domRestrict (ext f) hx, hrestrict]
        exact (hoff f).continuousAt
      exact hwithin.continuousAt (isClosed_cantorSet.isOpen_compl.mem_nhds hx)
  let E (f : C(cantorSet, ℝ)) : IntervalAmbient :=
    ⟨fun x => ext f x.val, (hcont f).comp continuous_subtype_val⟩
  refine ⟨E, Isometry.of_dist_eq fun f g => le_antisymm ?_ ?_⟩
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    change dist (ext f x.val) (ext g x.val) ≤ dist f g
    by_cases hx : x.val ∈ cantorSet
    · simp only [ext, dite_eq_left hx]
      exact ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨x.val, hx⟩
    · let z : D := ⟨x.val, hx⟩
      change dist (ext f x.val) (ext g x.val) ≤ _
      simp only [ext, dite_eq_right hx]
      rw [show (⟨x.val, hx⟩ : D) = z by rfl, hoff_eq, hoff_eq]
      exact weighted_dist_le _ _ _ _ (fun p _ => ρ.nonneg p z) (ρ.sum_finsupport (mem_univ z))
        (fun p _ => ContinuousMap.dist_apply_le_dist p)
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro p
    let x : Set.Icc (0 : ℝ) 1 := ⟨p.val, cantorSet_subset_unitInterval p.property⟩
    have he (f : C(cantorSet, ℝ)) : E f x = f p := by
      change ext f p.val = _
      simp [ext, p.property]
    simpa only [he] using (ContinuousMap.dist_apply_le_dist (f := E f) (g := E g) x)

/-- Every separable metric space embeds isometrically into the paper's ambient
space. The universal distance coordinates on the Cantor set are extended by
a common partition of unity, preserving all supremum distances. -/
theorem exists_isometry_interval {X : Type*} [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → IntervalAmbient, Isometry f := by
  obtain ⟨f, hf⟩ := exists_isometry_universal (X := X)
  obtain ⟨E, hE⟩ := cantor_extension
  let g (u : UniversalAmbient) : C(cantorSet, ℝ) :=
    ⟨u ∘ cantorSetHomeomorphNatToBool, u.continuous.comp cantorSetHomeomorphNatToBool.continuous⟩
  have hg : Isometry g := Isometry.of_dist_eq fun u v => by
    apply le_antisymm <;> apply (ContinuousMap.dist_le dist_nonneg).mpr
    · intro p
      exact ContinuousMap.dist_apply_le_dist (f := u) (g := v) (cantorSetHomeomorphNatToBool p)
    · intro p
      simpa [g] using (ContinuousMap.dist_apply_le_dist (f := g u) (g := g v)
        (cantorSetHomeomorphNatToBool.symm p))
  exact ⟨E ∘ g ∘ f, hE.comp (hg.comp hf)⟩

end KSPaper

#print axioms KSPaper.exists_isometry_interval

import KSAnnularAverage

open Filter Set TopologicalSpace

namespace KSPaper

/-- The clamped height used in the lift agrees with the atom norm away
from the origin. -/
theorem annularLift_apply_of_ne {M : Type*} [PseudoMetricSpace M] [Nonempty M]
    (o x : M) (h : x ≠ o) (i : ℕ) :
    ((annularLift o x) i).val = (annularWeights ‖basedAtom o x‖) i • basedAtom o x := by
  have hn : (1 : ℝ) ≤ ‖basedAtom o x‖ := by
    change 1 ≤ ‖(atom x o : UniformSpace.Completion (Measure₀ M))‖
    rw [UniformSpace.Completion.norm_coe]
    have ht := tv_le_packingNorm (atom x o)
    rw [tv_atom h] at ht
    exact (by norm_num : (1 : ℝ) ≤ 2).trans ht
  rw [annularLift_apply]
  change annularWeights (max 1 ‖basedAtom o x‖) i • basedAtom o x = _
  rw [max_eq_right hn]

theorem annularLift_origin {M : Type*} [PseudoMetricSpace M] [Nonempty M] (o : M) :
    annularLift o o = 0 := by
  have h : atom o o = 0 := Subtype.ext (sub_self _)
  have hz : basedAtom o o = 0 := by simp [basedAtom, h]
  apply lp.ext
  funext i
  apply Subtype.ext
  rw [annularLift_apply, hz, smul_zero]
  rfl

private noncomputable def samplePoint : ℕ → UniversalAmbient := denseSeq UniversalAmbient

private noncomputable def netPoint (k : ℕ) : LargeBase :=
  .inr ⟨samplePoint k, Set.mem_range_self k⟩

private noncomputable def cantorSamples : AnnularSamples UniversalAmbient LargeBase where
  ambient := samplePoint
  point := netPoint
  dense := denseRange_denseSeq UniversalAmbient
  dist_eq _ _ := rfl

private noncomputable def sampleLift (k : ℕ) : SchurTarget :=
  annularLift schurOrigin (netPoint k)

/-- The smoothed annular lift on the Cantor-space universal ambient. -/
noncomputable def smoothSchur : UniversalAmbient → SchurTarget :=
  smoothAnnular schurOrigin cantorSamples

theorem smoothSchur_locallyLipschitz : LocallyLipschitz smoothSchur :=
  smoothAnnular_locallyLipschitz schurOrigin cantorSamples

/-- Smoothing moves any sample within one quarter by at most ten. -/
theorem smoothSchur_close (x : UniversalAmbient) (l : ℕ)
    (hl : dist x (samplePoint l) < 1 / 4) :
    ‖smoothSchur x - sampleLift l‖ ≤ 10 :=
  smoothAnnular_close schurOrigin cantorSamples x l hl

theorem smoothSchur_sep (x y : UniversalAmbient) (hxy : 1 ≤ dist x y) :
    2 ≤ ‖smoothSchur x - smoothSchur y‖ :=
  smoothAnnular_sep schurOrigin cantorSamples x y hxy

theorem smoothSchur_bornologous (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖smoothSchur x - smoothSchur y‖ ≤ B :=
  smoothAnnular_bornologous schurOrigin cantorSamples R hR

theorem smoothSchur_log_bounds (x y : UniversalAmbient) (hd : 2 ≤ dist x y) :
    Real.sqrt (Real.log (1 + dist x y)) ≤ 22 * ‖smoothSchur x - smoothSchur y‖ ∧
    ‖smoothSchur x - smoothSchur y‖ ≤ 70 * Real.sqrt (Real.log (1 + dist x y)) :=
  smoothAnnular_log_bounds schurOrigin cantorSamples x y hd

/-- Every separable metric space admits a locally Lipschitz coarse embedding
into the same Schur target from the KS separation. -/
theorem schurTarget_locallyLipschitz_coarse_universal
    {X : Type*} [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → SchurTarget, LocallyLipschitz f ∧
      (∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖f x - f y‖ ≤ B) ∧
      ∀ x y, 2 ≤ dist x y →
        Real.sqrt (Real.log (1 + dist x y)) ≤ 22 * ‖f x - f y‖ ∧
        ‖f x - f y‖ ≤ 70 * Real.sqrt (Real.log (1 + dist x y)) := by
  obtain ⟨e, he⟩ := exists_isometry_universal (X := X)
  refine ⟨smoothSchur ∘ e, smoothSchur_locallyLipschitz.comp he.lipschitzWith.locallyLipschitz, ?_, ?_⟩
  · intro R hR
    obtain ⟨B, hB⟩ := smoothSchur_bornologous R hR
    exact ⟨B, fun x y h => hB (e x) (e y) ((he.dist_eq x y).trans_le h)⟩
  · intro x y h
    simpa only [Function.comp_apply, he.dist_eq] using
      smoothSchur_log_bounds (e x) (e y) ((he.dist_eq x y).trans_ge h)

end KSPaper

#print axioms KSPaper.smoothSchur_sep
#print axioms KSPaper.schurTarget_locallyLipschitz_coarse_universal

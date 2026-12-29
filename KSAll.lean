import KSFullUniversal
import KSFullSchur
import KSFullSchurCoarse
import KSIntervalSeparation

open TopologicalSpace

namespace KSPaper

/-- The same separable real Schur Banach space has both uniform linear KS
bounds, fails metric KS, and admits locally Lipschitz coarse embeddings of
all separable metric spaces with two-sided logarithmic distance bounds. -/
theorem schur_separation_universal :
    HasSchur SchurTarget ∧
    LinearKS SchurTarget (4 * (1 + Real.sqrt 20) * ((2 + Real.sqrt 20) * Real.sqrt 3)) ∧
    Permutation.LinearKSPerm SchurTarget
      (4 * (1 + Real.sqrt 20) * ((2 + Real.sqrt 20) * Real.sqrt 3)) ∧
    (¬ ∃ D, MetricKS SchurTarget D) ∧
    (∀ n : ℕ, 0 < n → Even n → ∃ F : MatrixBits n → SchurTarget,
      Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage F ∧
      selectorAverage F ≤ 2) ∧
    ∀ (X : Type u) [MetricSpace X] [SeparableSpace X],
      ∃ f : X → SchurTarget, LocallyLipschitz f ∧
        (∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖f x - f y‖ ≤ B) ∧
        ∀ x y, 2 ≤ dist x y →
          Real.sqrt (Real.log (1 + dist x y)) ≤ 22 * ‖f x - f y‖ ∧
          ‖f x - f y‖ ≤ 70 * Real.sqrt (Real.log (1 + dist x y)) := by
  obtain ⟨hSchur, _, hMetric, hWitness⟩ := schur_separation
  exact ⟨hSchur, schurTarget_linearKS, schurTarget_linearKSPerm, hMetric, hWitness,
    fun _ _ _ => schurTarget_locallyLipschitz_coarse_universal⟩

end KSPaper

#print axioms KSPaper.schur_separation_universal

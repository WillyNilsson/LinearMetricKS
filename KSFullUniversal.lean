import KSFull
import KSCoarse

namespace KSPaper

open TopologicalSpace

/-- All conclusions in one separable real Banach space, including coarse
universality and the two-sided logarithmic bounds. -/
theorem separation_universal :
    (∃ C, LinearKS LargeTarget C) ∧ (¬ ∃ D, MetricKS LargeTarget D) ∧
    (∀ n : ℕ, 0 < n → Even n → ∃ F : MatrixBits n → LargeTarget,
      Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage F ∧
      selectorAverage F ≤ 2) ∧
    ∀ (X : Type u) [MetricSpace X] [SeparableSpace X],
      ∃ f : X → LargeTarget,
        (∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖f x - f y‖ ≤ B) ∧
        ∀ x y, 2 ≤ dist x y →
          Real.sqrt (Real.log (1 + dist x y)) ≤ 2 * ‖f x - f y‖ ∧
            ‖f x - f y‖ ≤ 6 * Real.sqrt (Real.log (1 + dist x y)) := by
  refine ⟨⟨_, linearKS_completion measure₀_linearKS⟩,
    not_metricKS_of_witnesses (fun _ hn _ => large_target_metric_witness hn), ?_,
    fun _ _ _ => large_target_coarse_universal⟩
  intro n hn _
  obtain ⟨F, hF, hs⟩ := large_target_metric_witness hn
  have h := Real.sqrt_le_sqrt (log_le_log2_steps n)
  rw [Real.sqrt_mul (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] at h
  exact ⟨F, h.trans (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)), hs⟩

end KSPaper

#print axioms KSPaper.separation_universal

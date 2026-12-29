import KSAll

/- Regression tests for the three claims linked from the article.
   The expected propositions below are fixed independently of future
   edits to the source files. The explicit estimate uses the linear
   components of interval_separation, with their actual common constant. -/

open TopologicalSpace
namespace KSPaper

example :
    (∃ C, LinearKS IntervalTarget C ∧ Permutation.LinearKSPerm IntervalTarget C ∧
      LinearKS IntervalSchurTarget C ∧ Permutation.LinearKSPerm IntervalSchurTarget C) ∧
    HasSchur IntervalSchurTarget ∧
    (¬ ∃ D, MetricKS IntervalTarget D) ∧ (¬ ∃ D, MetricKS IntervalSchurTarget D) ∧
    ∀ n : ℕ, 0 < n → Even n →
      (∃ F : MatrixBits n → IntervalTarget,
        Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage F ∧ selectorAverage F ≤ 2) ∧
      (∃ F : MatrixBits n → IntervalSchurTarget,
        Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage F ∧ selectorAverage F ≤ 2) :=
  interval_separation

example {X : Type*} [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → IntervalTarget,
      (∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖f x - f y‖ ≤ B) ∧
      ∀ x y, 2 ≤ dist x y →
        Real.sqrt (Real.log (1 + dist x y)) ≤ 2 * ‖f x - f y‖ ∧
        ‖f x - f y‖ ≤ 6 * Real.sqrt (Real.log (1 + dist x y)) :=
  intervalTarget_coarse_universal

example {X : Type*} [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → IntervalSchurTarget, LocallyLipschitz f ∧
      (∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖f x - f y‖ ≤ B) ∧
      ∀ x y, 2 ≤ dist x y →
        Real.sqrt (Real.log (1 + dist x y)) ≤ 22 * ‖f x - f y‖ ∧
        ‖f x - f y‖ ≤ 70 * Real.sqrt (Real.log (1 + dist x y)) :=
  intervalSchur_coarse_universal

/-- The displayed common bound for both interval targets in the main theorem.
This is the larger of the two bounds in the paper. -/
theorem interval_selector_bound :
    let C : ℝ := 4 * (1 + Real.sqrt 20) * ((2 + Real.sqrt 20) * Real.sqrt 3)
    LinearKS IntervalTarget C ∧ Permutation.LinearKSPerm IntervalTarget C ∧
    LinearKS IntervalSchurTarget C ∧ Permutation.LinearKSPerm IntervalSchurTarget C := by
  have hlin := linearKS_completion (measure₀_linearKS (M := IntervalBase))
  have hperm := Permutation.linearKSPerm_completion (Permutation.measure₀_linearKSPerm (M := IntervalBase))
  have hslin := l1_linearKS (E := fun j => annulus intervalOrigin j) (fun j n hn z => by
    simpa only [rad_map] using hlin n hn (fun i k => (annulus intervalOrigin j).subtypeₗᵢ (z i k)))
  have hsperm := l1_linearKSPerm (E := fun j => annulus intervalOrigin j) (fun j n hn z => by
    simpa only [rad_map] using hperm n hn (fun i k => (annulus intervalOrigin j).subtypeₗᵢ (z i k)))
  exact ⟨hlin, hperm, hslin, hsperm⟩

end KSPaper

#print axioms KSPaper.interval_selector_bound

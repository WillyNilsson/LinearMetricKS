import KSRandom
import KSSeparation

namespace KSPaper

/-- A single separable real Banach space has linear KS with a universal
constant, and every positive even size gives a metric witness with a
logarithmically growing ratio. -/
theorem separation :
    (∃ C, LinearKS Target C) ∧ (¬ ∃ D, MetricKS Target D) ∧
      ∀ n : ℕ, 0 < n → Even n → ∃ F : MatrixBits n → Target,
        Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage F ∧
        selectorAverage F ≤ 2 :=
  ⟨⟨_, linearKS_completion measure₀_linearKS⟩, target_not_metricKS,
    fun _ hn _ => ⟨targetWitness, target_witness_log hn⟩⟩

end KSPaper

#print axioms KSPaper.separation

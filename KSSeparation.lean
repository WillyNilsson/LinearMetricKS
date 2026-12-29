import KSMetric
import KSNorm
import KSCompletion
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
open TopologicalSpace

namespace KSPaper

/-- Countable disjoint union of all binary matrix spaces. The metric gluing
preserves the given metric on every summand. -/
abbrev Base := Σ n : ℕ, MatrixBits n

noncomputable instance : MetricSpace Base := Metric.Sigma.metricSpace
instance : Countable Base := inferInstanceAs (Countable (Σ n : ℕ, MatrixBits n))
instance : Nonempty Base := ⟨⟨0, fun _ _ => false⟩⟩

theorem base_inclusion_isometry (n : ℕ) :
    Isometry (fun x : MatrixBits n => (⟨n, x⟩ : Base)) :=
  Metric.Sigma.isometry_mk n

instance separable_measure₀ {M : Type*} [PseudoMetricSpace M] [Countable M] [Nonempty M] :
    SeparableSpace (Measure₀ M) := by
  classical
  let o : M := Classical.choice inferInstance
  let s := Set.range (fun x : M => atom x o)
  have hc : s.Countable := Set.countable_range _
  have hs : TopologicalSpace.IsSeparable (Submodule.span ℝ s : Set (Measure₀ M)) :=
    hc.isSeparable.span
  have ht : Submodule.span ℝ s = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro m
    rw [← atom_decomposition m o]
    exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self x)))
  rw [ht, Submodule.top_coe] at hs
  exact isSeparable_univ_iff.mp hs

abbrev Target := UniformSpace.Completion (Measure₀ Base)

noncomputable def targetWitness {n : ℕ} (x : MatrixBits n) : Target :=
  (atom (⟨n, x⟩ : Base) (⟨n, fun _ _ => false⟩ : Base) : Measure₀ Base)

theorem target_witness_norm {n : ℕ} (x y : MatrixBits n) :
    ‖targetWitness x - targetWitness y‖ = ‖atom (M := Base) ⟨n, x⟩ ⟨n, y⟩‖ := by
  unfold targetWitness
  rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe, atom_sub]

theorem target_witness {n : ℕ} (hn : 0 < n) :
    Real.sqrt (1 + Nat.log 2 n) ≤ rowAverage (@targetWitness n) ∧
      selectorAverage (@targetWitness n) ≤ 2 := by
  apply metric_witness hn
  · intro x y hd
    rw [target_witness_norm]
    have h := (base_inclusion_isometry n).dist_eq x y
    exact norm_atom_log_lower _ _ hn (h.trans hd).ge
  · intro x y hd
    rw [target_witness_norm]
    have h := (base_inclusion_isometry n).dist_eq x y
    exact (norm_atom_one (h.trans hd)).le

/-- The witness has the claimed natural-log growth, with the exact selected
average bounded by two. -/
theorem target_witness_log {n : ℕ} (hn : 0 < n) :
    Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage (@targetWitness n) ∧
      selectorAverage (@targetWitness n) ≤ 2 := by
  obtain ⟨hl, hr⟩ := target_witness hn
  refine ⟨?_, hr⟩
  have hp : (1 + (n : ℝ)) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (show 1 + n ≤ 2 ^ (Nat.log 2 n + 1) from by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      omega)
  have he := (Real.log_le_log_iff (by positivity : 0 < 1 + (n : ℝ))
    (by positivity : 0 < (2 : ℝ) ^ (Nat.log 2 n + 1))).mpr hp
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one, show ((Nat.log 2 n : ℕ) : ℝ) + 1 = 1 + Nat.log 2 n by ring, mul_comm _ (Real.log 2)] at he
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))

/-- The metric failure already holds in this one separable real Banach space. -/
theorem target_not_metricKS : ¬ ∃ C, MetricKS Target C :=
  not_metricKS_of_witnesses (fun _ hn _ => ⟨targetWitness, target_witness hn⟩)

/-- The only remaining input to the separation is the linear bound on the dense
subspace of finitely supported zero-mass measures. -/
theorem separation_of_linear {C : ℝ} (h : LinearKS (Measure₀ Base) C) :
    LinearKS Target C ∧ ¬ ∃ D, MetricKS Target D :=
  ⟨linearKS_completion h, target_not_metricKS⟩

example : CompleteSpace Target := inferInstance
example : SeparableSpace Target := inferInstance
noncomputable example : NormedSpace ℝ Target := inferInstance

end KSPaper

#print axioms KSPaper.target_witness
#print axioms KSPaper.target_witness_log
#print axioms KSPaper.separation_of_linear

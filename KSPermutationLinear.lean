import KSFullUniversal
import KSPermutationScalar

namespace KSPaper.Permutation

open KSSelection (avg rowLength selectedLength)

/-- Linear KS with the selected column indices drawn as one uniform permutation. -/
def LinearKSPerm (E : Type*) [NormedAddCommGroup E] [Module ℝ E] (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ z : Fin n → Fin n → E,
    avg (fun i => rad (z i)) ≤
      C * avg (fun σ : Equiv.Perm (Fin n) => rad (fun i => z i (σ i)))

/-- For size one the two sides agree before multiplication by the KS constant. -/
theorem linear_perm_one {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (z : Fin 1 → Fin 1 → E) :
    avg (fun i => rad (z i)) =
      avg (fun σ : Equiv.Perm (Fin 1) => rad (fun i => z i (σ i))) := by
  have hr (i : Fin 1) : rad (z i) = rad (z 0) :=
    congrArg (fun k => rad (z k)) (Subsingleton.elim i 0)
  have hc (σ : Equiv.Perm (Fin 1)) : (fun i => z i (σ i)) = z 0 := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    rw [Subsingleton.elim (σ 0) 0]
  simp only [hr, hc, avg_constant]

theorem avg_profile_perm_le {E X : Type*} [NormedAddCommGroup E] {n : ℕ}
    (hn : 0 < n) (c : E → X → ℝ) (S : Finset X) (z : Fin n → Fin n → E) :
    avg (fun i => profile c S (z i)) ≤
      4 * avg (fun σ : Equiv.Perm (Fin n) => profile c S (fun i => z i (σ i))) := by
  simp only [profile, avg_add, avg_finset, mul_add, Finset.mul_sum]
  apply add_le_add
  · simpa only [avg, Fintype.card_fin, rowLength, selectedLength] using
      (scalar_selection_perm hn (fun i j => ‖z i j‖))
  · apply Finset.sum_le_sum
    intro x _
    simpa only [avg, Fintype.card_fin, rowLength, selectedLength] using
      (scalar_selection_perm hn (fun i j => c (z i j) x))

/-- The two-sided estimate used in the paper also yields permutation linear KS,
at the same constant as the independent-selector deduction. -/
theorem linearKSPerm_of_profile {E X : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c : E → X → ℝ) (U L : ℝ) (hU : 0 ≤ U)
    (finite_support : ∀ z, ∃ S : Finset X, ∀ x ∉ S, c z x = 0)
    (comparison : ∀ {n : ℕ} (v : Fin n → E) (S : Finset X),
      (∀ i x, x ∉ S → c (v i) x = 0) →
      rad v ≤ U * profile c S v ∧ profile c S v ≤ L * rad v) :
    LinearKSPerm E (4 * U * L) := by
  classical
  intro n hn z
  choose T hT using finite_support
  let S := (Finset.univ : Finset (Fin n)).biUnion fun i =>
    (Finset.univ : Finset (Fin n)).biUnion fun j => T (z i j)
  have outside : ∀ i j x, x ∉ S → c (z i j) x = 0 := by
    intro i j x hx
    apply hT
    intro hxT
    exact hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, hxT⟩⟩)
  have rows := avg_mono (fun i =>
    (comparison (z i) S (fun j x h => outside i j x h)).1)
  have selected := avg_mono (fun σ : Equiv.Perm (Fin n) =>
    (comparison (fun i => z i (σ i)) S (fun i x h => outside i (σ i) x h)).2)
  rw [avg_mul] at rows selected
  calc
    _ ≤ U * avg (fun i => profile c S (z i)) := rows
    _ ≤ U * (4 * avg (fun σ : Equiv.Perm (Fin n) => profile c S (fun i => z i (σ i)))) :=
      mul_le_mul_of_nonneg_left (avg_profile_perm_le hn c S z) hU
    _ ≤ U * (4 * (L * avg (fun σ : Equiv.Perm (Fin n) => rad (fun i => z i (σ i))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left selected (by norm_num)) hU
    _ = _ := by ring

/-- Continuity of the finite averages transfers permutation KS through a dense
linear isometry. -/
theorem linearKSPerm_of_dense_isometry {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) (hf : DenseRange f)
    {C : ℝ} (h : LinearKSPerm E C) : LinearKSPerm F C := by
  intro n hn z
  have hd : DenseRange (fun a : Fin n → Fin n → E => fun i j => f (a i j)) :=
    DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => hf))
  have hl : Continuous (fun a : Fin n → Fin n → F => avg fun i => rad (a i)) :=
    continuous_avg _ (fun i => (continuous_rad n).comp (continuous_apply i))
  have hr : Continuous (fun a : Fin n → Fin n → F =>
      C * avg (fun σ : Equiv.Perm (Fin n) => rad (fun i => a i (σ i)))) :=
    continuous_const.mul (continuous_avg _ fun σ => (continuous_rad n).comp
      (continuous_pi fun i => (continuous_apply (σ i)).comp (continuous_apply i)))
  exact hd.induction_on z (isClosed_le hl hr) (fun a => by
    simpa only [rad_map] using h n hn a)

theorem linearKSPerm_completion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℝ} (h : LinearKSPerm E C) : LinearKSPerm (UniformSpace.Completion E) C :=
  linearKSPerm_of_dense_isometry UniformSpace.Completion.toComplₗᵢ
    UniformSpace.Completion.denseRange_coe h

theorem measure₀_linearKSPerm {M : Type*} [PseudoMetricSpace M] [Nonempty M] :
    LinearKSPerm (Measure₀ M) (4 * (1 + Real.sqrt 20) * ((2 + Real.sqrt 20) * Real.sqrt 3)) := by
  apply linearKSPerm_of_profile (fun (m : Measure₀ M) x => m.val x) _ _ (by positivity)
  · intro m
    exact ⟨m.val.support, fun x hx => Finsupp.notMem_support_iff.mp hx⟩
  · intro _ v S h
    exact random_comparison v S (fun i _ hx => by
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hx) (h i _ hn))

/-- The same Banach space from the separation theorem satisfies permutation
linear KS. Its metric failure and coarse universality are KSPaper.separation_universal. -/
theorem large_target_linearKSPerm :
    LinearKSPerm LargeTarget (4 * (1 + Real.sqrt 20) * ((2 + Real.sqrt 20) * Real.sqrt 3)) :=
  linearKSPerm_completion measure₀_linearKSPerm

end KSPaper.Permutation

#print axioms KSPaper.Permutation.linear_perm_one
#print axioms KSPaper.Permutation.linearKSPerm_of_profile
#print axioms KSPaper.Permutation.large_target_linearKSPerm

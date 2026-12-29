import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import KSLinear

open scoped BigOperators Topology
open Filter

namespace KSPaper

/-- Weak nullity of a sequence, expressed by testing against the real continuous dual. -/
def WeakNull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℕ → E) : Prop :=
  ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (u n)) atTop (𝓝 0)

/-- Sequential Schur property. Subtracting a weak limit reduces to weakly null sequences. -/
def HasSchur (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ u : ℕ → E, WeakNull u → Tendsto u atTop (𝓝 0)

theorem HasSchur.tendsto_of_weak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : HasSchur E) (u : ℕ → E) (x : E)
    (hu : ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    Tendsto u atTop (𝓝 x) := by
  have hh : WeakNull (fun n => u n - x) := by
    intro f
    simpa only [map_sub, sub_self] using (hu f).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
  simpa only [sub_add_cancel, zero_add] using (h _ hh).add (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))

theorem HasSchur.of_bounded_below {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : HasSchur F) (A : E →L[ℝ] F)
    (C : ℝ) (hA : ∀ x, ‖x‖ ≤ C * ‖A x‖) : HasSchur E := by
  intro u hu
  have hw : WeakNull (fun n => A (u n)) := fun f => hu (f.comp A)
  have ht := (hF _ hw).norm
  have hc : Tendsto (fun n => C * ‖A (u n)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hA (u n)) hc

section L1

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]

omit [∀ i, NormedSpace ℝ (E i)] in
theorem l1_hasSum_norm (w : lp E 1) : HasSum (fun i => ‖w i‖) ‖w‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp : (0 : ℝ) < ENNReal.toReal 1) w

omit [∀ i, NormedSpace ℝ (E i)] in
theorem l1_norm (w : lp E 1) : ‖w‖ = ∑' i, ‖w i‖ := (l1_hasSum_norm w).tsum_eq.symm

private theorem dual_summable (g : ∀ i, E i →L[ℝ] ℝ) (hg : ∀ i, ‖g i‖ ≤ 1) (w : lp E 1) :
    Summable (fun i => g i (w i)) := by
  apply Summable.of_norm_bounded (l1_hasSum_norm w).summable
  intro i
  exact (g i).le_of_opNorm_le (hg i) _ |>.trans_eq (one_mul _)

/-- Any family of coordinate functionals bounded by one defines one continuous
linear functional on the ℓ₁-sum. -/
noncomputable def l1Functional (g : ∀ i, E i →L[ℝ] ℝ) (hg : ∀ i, ‖g i‖ ≤ 1) :
    lp E 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w => ∑' i, g i (w i)
      map_add' := fun x y => by
        simpa only [lp.coeFn_add, Pi.add_apply, map_add] using
          (dual_summable g hg x).tsum_add (dual_summable g hg y)
      map_smul' := fun c w => by
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
        exact (dual_summable g hg w).tsum_const_smul c }
    1 (fun w => by
      rw [one_mul, l1_norm]
      have hle (i : ι) := ((g i).le_of_opNorm_le (hg i) (w i)).trans_eq (one_mul _)
      have hs := (l1_hasSum_norm w).summable
      have ha := Summable.of_nonneg_of_le (fun i => norm_nonneg (g i (w i))) hle hs
      exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum hle hs))

theorem l1Functional_apply (g : ∀ i, E i →L[ℝ] ℝ) (hg : ∀ i, ‖g i‖ ≤ 1) (w : lp E 1) :
    l1Functional g hg w = ∑' i, g i (w i) := rfl

private theorem sum_block_lower (g : ∀ i, E i →L[ℝ] ℝ) (hg : ∀ i, ‖g i‖ ≤ 1)
    (w : lp E 1) (S : Finset ι) (hS : ∀ i ∈ S, g i (w i) = ‖w i‖) :
    2 * (∑ i ∈ S, ‖w i‖) - ‖w‖ ≤ l1Functional g hg w := by
  classical
  let a := fun i => if i ∈ S then 2 * ‖w i‖ else 0
  have ha : HasSum a (∑ i ∈ S, 2 * ‖w i‖) := by
    have hs : HasSum a (∑ i ∈ S, a i) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => ite_eq_right hi)
    have he : (∑ i ∈ S, a i) = ∑ i ∈ S, 2 * ‖w i‖ :=
      Finset.sum_congr rfl (fun i hi => ite_eq_left hi)
    rwa [he] at hs
  have hdiff := ha.sub (l1_hasSum_norm w)
  calc
    _ = ∑' i, (a i - ‖w i‖) := by rw [Finset.mul_sum, hdiff.tsum_eq]
    _ ≤ _ := hdiff.summable.tsum_le_tsum (fun i => ?_) (dual_summable g hg w)
  by_cases hi : i ∈ S
  · simp only [a, ite_eq_left hi, hS i hi]
    linarith
  · simp only [a, ite_eq_right hi, zero_sub]
    have h := (g i).le_of_opNorm_le (hg i) (w i)
    rw [one_mul, Real.norm_eq_abs, abs_le] at h
    exact h.1

private theorem prefix_tendsto {u : ℕ → lp E 1} (hu : WeakNull u)
    (hc : ∀ i, HasSchur (E i)) (S : Finset ι) :
    Tendsto (fun n => ∑ i ∈ S, ‖u n i‖) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert i S hi ih =>
    have hw : WeakNull (fun n => u n i) := fun f => hu (f.comp (lp.evalCLM ℝ E 1 i))
    have ht := (hc i _ hw).norm
    simpa only [Finset.sum_insert hi, norm_zero, zero_add] using ht.add ih

/-- An ℓ₁-sum of real Schur spaces is Schur. The proof constructs disjoint finite
blocks and combines their norming functionals into one dual functional. -/
theorem hasSchur_l1 (hc : ∀ i, HasSchur (E i)) : HasSchur (lp E 1) := by
  classical
  intro u hu
  by_contra ht
  rw [Metric.tendsto_atTop] at ht
  push Not at ht
  obtain ⟨ε, hε, hbad⟩ := ht
  have step (S : Finset ι) (m : ℕ) :
      ∃ (n : ℕ) (T : Finset ι), S ⊆ T ∧ m ≤ n ∧ ε ≤ ‖u n‖ ∧
        (∑ i ∈ S, ‖u n i‖) < ε / 8 ∧ ‖u n‖ - ∑ i ∈ T, ‖u n i‖ < ε / 8 := by
    have hp := Metric.tendsto_atTop.mp (prefix_tendsto hu hc S) (ε / 8) (by linarith)
    obtain ⟨N, hN⟩ := hp
    obtain ⟨n, hn, hb⟩ := hbad (max N m)
    have hsmall := hN n ((le_max_left N m).trans hn)
    have htail := Metric.tendsto_atTop.mp (l1_hasSum_norm (u n)) (ε / 8) (by linarith)
    obtain ⟨T, hT⟩ := htail
    have hlarge := hT (S ∪ T) (Finset.subset_union_right)
    refine ⟨n, S ∪ T, Finset.subset_union_left, (le_max_right N m).trans hn,
      by simpa only [dist_zero_right] using hb, ?_, ?_⟩
    · simpa only [dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (u n i))] using hsmall
    · rw [Real.dist_eq, abs_lt] at hlarge
      linarith [hlarge.1]
  choose sample next hsub hn hb hp ht using step
  let cuts : ℕ → Finset ι := Nat.rec ∅ (fun n S => next S n)
  have hstep (n : ℕ) : cuts n ⊆ cuts (n + 1) := hsub (cuts n) n
  have hmono : Monotone cuts := monotone_nat_of_le_succ hstep
  let block (n : ℕ) := cuts (n + 1) \ cuts n
  have hdisj {a b : ℕ} {i : ι} (ha : i ∈ block a) (hb : i ∈ block b) : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact (Finset.mem_sdiff.mp hb).2 (hmono hab (Finset.mem_sdiff.mp ha).1)
    · exact (Finset.mem_sdiff.mp ha).2 (hmono hba (Finset.mem_sdiff.mp hb).1)
  let v (n : ℕ) := u (sample (cuts n) n)
  choose g hg hgval using fun (n : ℕ) (i : ι) => exists_dual_vector'' ℝ (v n i)
  let F (i : ι) : E i →L[ℝ] ℝ :=
    if h : ∃ n, i ∈ block n then g (Classical.choose h) i else 0
  have hF (i : ι) : ‖F i‖ ≤ 1 := by
    unfold F
    split_ifs
    · exact hg _ _
    · simp
  have hval (n : ℕ) (i : ι) (hi : i ∈ block n) : F i (v n i) = ‖v n i‖ := by
    have hex : ∃ m, i ∈ block m := ⟨n, hi⟩
    have he := hdisj (Classical.choose_spec hex) hi
    unfold F
    rw [dite_eq_left hex, he]
    exact hgval _ _
  have bound (n : ℕ) : ε / 2 ≤ l1Functional F hF (v n) := by
    have hblock := sum_block_lower F hF (v n) (block n) (hval n)
    have hsum : (∑ i ∈ block n, ‖v n i‖) + (∑ i ∈ cuts n, ‖v n i‖) =
        ∑ i ∈ cuts (n + 1), ‖v n i‖ := Finset.sum_sdiff (hstep n)
    have hlarge : ‖v n‖ - ∑ i ∈ cuts (n + 1), ‖v n i‖ < ε / 8 := ht (cuts n) n
    have hsmall : (∑ i ∈ cuts n, ‖v n i‖) < ε / 8 := hp (cuts n) n
    have hbig : ε ≤ ‖v n‖ := hb (cuts n) n
    linarith
  have hh := Metric.tendsto_atTop.mp (hu (l1Functional F hF)) (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := hh
  have hlt := hN _ (hn (cuts N) N)
  rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hlt
  exact (not_lt_of_ge (bound N)) hlt.2

theorem hasSchur_scalar_l1 (ι : Type*) : HasSchur (lp (fun _ : ι => ℝ) 1) :=
  hasSchur_l1 (fun _ u hu => by
    simpa using hu (ContinuousLinearMap.id ℝ ℝ))

end L1

end KSPaper

#print axioms KSPaper.HasSchur.tendsto_of_weak
#print axioms KSPaper.hasSchur_l1
#print axioms KSPaper.hasSchur_scalar_l1

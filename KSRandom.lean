import KSCommon
import KSMoments
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

namespace KSPaper

open KSSelection (avg)

variable {M : Type*} [PseudoMetricSpace M] [Nonempty M]

private noncomputable def evalAt (x : M) : Measure₀ M →ₗ[ℝ] ℝ :=
  (Finsupp.lapply x).comp (totalMass M).ker.subtype

private theorem signed_map {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] {n : ℕ} (H : E →ₗ[ℝ] F) (v : Fin n → E)
    (eps : Fin n → Bool) :
    H (signedOn Finset.univ v eps) = signedOn Finset.univ (fun i => H (v i)) eps := by
  simp only [signedOn, map_sum, map_smul]

private theorem support_signed {n : ℕ} (v : Fin n → Measure₀ M)
    (S : Finset M) (hv : ∀ i, (v i).val.support ⊆ S) (eps : Fin n → Bool) :
    (signedOn Finset.univ v eps).val.support ⊆ S := by
  intro x hx
  by_contra hn
  have he (i : Fin n) : (v i).val x = 0 :=
    Finsupp.notMem_support_iff.mp (fun h => hn (hv i h))
  have hz : (signedOn Finset.univ v eps).val x = 0 := by
    change evalAt x (signedOn Finset.univ v eps) = 0
    rw [signed_map]
    simp [signedOn, evalAt, he]
  exact (Finsupp.mem_support_iff.mp hx) hz

private noncomputable def weightedMap (S : Finset M) (ν : M → ℝ) :
    Measure₀ M →ₗ[ℝ] PiLp 2 (fun _ : S => ℝ) :=
  (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun x : S => (LinearMap.lsmul ℝ ℝ ((Real.sqrt (ν x.val))⁻¹)).comp (evalAt x.val))

private theorem weighted_norm (S : Finset M) (ν : M → ℝ)
    (hν : ∀ x ∈ S, 0 < ν x) (m : Measure₀ M) :
    ‖weightedMap S ν m‖ = Real.sqrt (energySq S ν m.val) := by
  rw [PiLp.norm_eq_of_L2]
  congr 1
  unfold energySq
  rw [← Finset.sum_coe_sort S (fun x => m.val x ^ 2 / ν x)]
  apply Finset.sum_congr rfl
  intro x _
  change |(Real.sqrt (ν x.val))⁻¹ * m.val x.val| ^ 2 = _
  rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt (hν _ x.property).le, div_eq_mul_inv, mul_comm]

private noncomputable def l2 {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, f i ^ 2)

private theorem l2_norm {n : ℕ} (f : Fin n → ℝ) : l2 f = ‖WithLp.toLp 2 f‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [l2, Real.norm_eq_abs, sq_abs]

private theorem l2_add {n : ℕ} (f g : Fin n → ℝ) : l2 (f + g) ≤ l2 f + l2 g := by
  simp only [l2_norm, WithLp.toLp_add]
  exact norm_add_le _ _

private theorem l2_mono {n : ℕ} {f g : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i) : l2 f ≤ l2 g :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hf i) (h i) 2)

private theorem l2_mul {n : ℕ} (a : ℝ) (ha : 0 ≤ a) (f : Fin n → ℝ) :
    l2 (fun i => a * f i) = a * l2 f := by
  simp only [l2_norm]
  change ‖WithLp.toLp 2 (a • f)‖ = _
  exact (norm_smul a (WithLp.toLp 2 f)).trans (by rw [Real.norm_eq_abs, abs_of_nonneg ha])

private theorem l2_const {n : ℕ} (a : ℝ) (ha : 0 ≤ a) :
    l2 (fun _ : Fin n => a) = Real.sqrt n * a := by
  unfold l2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq ha]

private theorem rad_packing_le {n : ℕ} (P : Packing M) (v : Fin n → Measure₀ M) :
    rad (fun i => packingMap P (v i)) ≤ rad v := by
  change avg (fun eps => ‖signedOn Finset.univ (fun i => packingMap P (v i)) eps‖) ≤
    avg (fun eps => ‖signedOn Finset.univ v eps‖)
  apply avg_mono
  intro eps
  rw [← signed_map (packingMap P) v eps]
  exact norm_packingMap_le _ _

private theorem coord_sum_le_rad {n : ℕ} (S : Finset M) (v : Fin n → Measure₀ M)
    (hv : ∀ i, (v i).val.support ⊆ S) :
    (∑ x ∈ S, l2 (fun i => (v i).val x)) ≤ Real.sqrt 3 * rad v := by
  have hc : ∀ x : M, l2 (fun i => (v i).val x) ≤ Real.sqrt 3 * rad (fun i => (v i).val x) := by
    intro x
    have h := (hilbert_rad (fun i => (v i).val x)).1
    simp only [Real.norm_eq_abs, sq_abs] at h
    have hs := (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))).mp h
    simpa [l2, mul_comm] using hs
  have hr : (∑ x ∈ S, rad (fun i => (v i).val x)) ≤ rad v := by
    change (∑ x ∈ S, avg (fun eps => ‖signedOn Finset.univ (fun i => evalAt x (v i)) eps‖)) ≤
      avg (fun eps => ‖signedOn Finset.univ v eps‖)
    rw [← avg_finset]
    apply avg_mono
    intro eps
    have hm (x : M) : ‖signedOn Finset.univ (fun i => evalAt x (v i)) eps‖ =
        |(signedOn Finset.univ v eps).val x| := by
      rw [← signed_map (evalAt x) v eps, Real.norm_eq_abs]
      rfl
    simp only [hm]
    change (∑ x ∈ S, |(signedOn Finset.univ v eps).val x|) ≤ ‖signedOn Finset.univ v eps‖
    rw [← tv_on _ _ (support_signed v S hv eps)]
    exact tv_le_packingNorm _
  calc
    _ ≤ ∑ x ∈ S, Real.sqrt 3 * rad (fun i => (v i).val x) := Finset.sum_le_sum fun x _ => hc x
    _ = Real.sqrt 3 * ∑ x ∈ S, rad (fun i => (v i).val x) := by rw [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)

/-- The weighted mass selected in the random-sum proof has exactly the
normalizing energy needed for the square sum. -/
private theorem normalized_energy {n : ℕ} (S : Finset M) (v : Fin n → Measure₀ M)
    (hpos : ∀ x ∈ S, 0 < l2 (fun i => (v i).val x)) :
    let b := ∑ x ∈ S, l2 (fun i => (v i).val x)
    let ν := fun x => l2 (fun i => (v i).val x) / b
    0 < b → (∀ x ∈ S, 0 < ν x) ∧ (∑ x ∈ S, ν x = 1) ∧
      (∑ i, energySq S ν (v i).val) = b ^ 2 := by
  dsimp only
  intro hb
  let h := fun x => l2 (fun i => (v i).val x)
  let b := ∑ x ∈ S, h x
  have hself : ∑ x ∈ S, h x / b = 1 := by rw [← Finset.sum_div, div_self (ne_of_gt hb)]
  refine ⟨fun x hx => div_pos (hpos x hx) hb, hself, ?_⟩
  unfold energySq
  rw [Finset.sum_comm]
  change (∑ x ∈ S, ∑ i, (v i).val x ^ 2 / (h x / b)) = b ^ 2
  calc
    _ = ∑ x ∈ S, h x * b := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_div]
      have hs : h x ^ 2 = ∑ i, (v i).val x ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [← hs]
      have hne := (hpos x hx).ne'
      field_simp
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Two-sided comparison of the random norm with the profile in the paper. -/
theorem random_comparison {n : ℕ} (v : Fin n → Measure₀ M) (S₀ : Finset M)
    (hv : ∀ i, (v i).val.support ⊆ S₀) :
    rad v ≤ (1 + Real.sqrt 20) * profile (fun m x => m.val x) S₀ v ∧
      profile (fun m x => m.val x) S₀ v ≤ (2 + Real.sqrt 20) * Real.sqrt 3 * rad v := by
  classical
  let h := fun x => l2 (fun i => (v i).val x)
  let S := S₀.filter (fun x => 0 < h x)
  let B := ∑ x ∈ S, h x
  let A := l2 fun i => ‖v i‖
  let C := Real.sqrt 20
  have hs : ∀ i, (v i).val.support ⊆ S := by
    intro i x hx
    refine Finset.mem_filter.mpr ⟨hv i hx, Real.sqrt_pos.mpr ?_⟩
    exact (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ((v j).val x)) (Finset.mem_univ i))
  have hprof : profile (fun m : Measure₀ M => fun x => m.val x) S₀ v = A + B := by
    unfold profile
    congr 1
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxn =>
      le_antisymm (not_lt.mp fun hp => hxn (Finset.mem_filter.mpr ⟨hx, hp⟩)) (Real.sqrt_nonneg _)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hBR : B ≤ Real.sqrt 3 * rad v := coord_sum_le_rad S v hs
  by_cases hzero : B = 0
  · have vz : v = 0 := by
      funext i
      apply Subtype.ext
      ext x
      by_contra hne
      have hx := hs i (Finsupp.mem_support_iff.mpr hne)
      have hp := (Finset.mem_filter.mp hx).2
      have hb : h x ≤ B := Finset.single_le_sum (fun _ _ => Real.sqrt_nonneg _) hx
      linarith
    subst v
    simp [rad, profile, avg_constant]
  have hBpos := lt_of_le_of_ne hB (Ne.symm hzero)
  let ν := fun x => h x / B
  obtain ⟨hν, hmass, henergy⟩ := normalized_energy S v
    (fun x hx => (Finset.mem_filter.mp hx).2) hBpos
  have hW : l2 (fun i => ‖weightedMap S ν (v i)‖) = B := by
    simp only [weighted_norm S ν hν]
    unfold l2
    rw [show (∑ i, (Real.sqrt (energySq S ν (v i).val)) ^ 2) =
      ∑ i, energySq S ν (v i).val by
        apply Finset.sum_congr rfl
        intro i _
        exact Real.sq_sqrt (Finset.sum_nonneg fun x hx =>
          div_nonneg (sq_nonneg _) (hν x hx).le), henergy, Real.sqrt_sq hB]
  have common (δ : ℝ) (hδ : 0 < δ) :
      ∃ P : Packing M,
        (∀ i, ‖v i‖ ≤ ‖packingMap P (v i)‖ + C * ‖weightedMap S ν (v i)‖ + δ) ∧
        ∀ eps : Fin n → Bool, ‖signedOn Finset.univ v eps‖ ≤
          ‖packingMap P (signedOn Finset.univ v eps)‖ +
            C * ‖weightedMap S ν (signedOn Finset.univ v eps)‖ + δ := by
    let list : Sum (Fin n) (Fin n → Bool) → Measure₀ M :=
      Sum.elim v (signedOn Finset.univ v)
    have hl : ∀ i, (list i).val.support ⊆ S := by
      intro i
      cases i with
      | inl i => exact hs i
      | inr eps => exact support_signed v S hs eps
    obtain ⟨P, hp⟩ := common_finite_test S ν hν hmass list hl δ hδ
    exact ⟨P, fun i => by simpa only [list, Sum.elim_inl, weighted_norm S ν hν] using hp (Sum.inl i),
      fun eps => by simpa only [list, Sum.elim_inr, weighted_norm S ν hν] using hp (Sum.inr eps)⟩
  have upper : rad v ≤ A + C * B := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨P, -, hp⟩ := common δ hδ
    have havg := avg_mono hp
    simp only [avg_add, avg_mul, avg_constant, signed_map] at havg
    change rad v ≤ rad (fun i => packingMap P (v i)) +
      C * rad (fun i => weightedMap S ν (v i)) + δ at havg
    have hP := (hilbert_rad (fun i => packingMap P (v i))).2
    have hW' := (hilbert_rad (fun i => weightedMap S ν (v i))).2
    change rad (fun i => weightedMap S ν (v i)) ≤ l2 _ at hW'
    rw [hW] at hW'
    have hPA : l2 (fun i => ‖packingMap P (v i)‖) ≤ A :=
      l2_mono (fun _ => norm_nonneg _) (fun i => norm_packingMap_le P (v i))
    exact havg.trans (add_le_add_left
      (add_le_add (hP.trans hPA) (mul_le_mul_of_nonneg_left hW' hC)) _)
  have lower : A ≤ Real.sqrt 3 * rad v + C * B := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let D := Real.sqrt (n : ℝ)
    let δ := ε / (D + 1)
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hDδ : D * δ ≤ ε := by
      dsimp [δ]
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < D + 1)]
      nlinarith
    obtain ⟨P, hp, -⟩ := common δ hδ
    let p := fun i : Fin n => ‖packingMap P (v i)‖
    let w := fun i : Fin n => C * ‖weightedMap S ν (v i)‖
    let d := fun _ : Fin n => δ
    have hm : A ≤ l2 ((p + w) + d) := l2_mono (fun _ => norm_nonneg _) hp
    have hw : l2 w = C * B := (l2_mul C hC _).trans (congrArg (C * ·) hW)
    have hd : l2 d = D * δ := l2_const δ hδ.le
    have hP := (hilbert_rad (fun i => packingMap P (v i))).1
    have hP' : l2 p ≤ Real.sqrt 3 * rad v := by
      have h := (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))).mp hP
      rw [mul_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (rad_packing_le P v) (Real.sqrt_nonneg _))
    exact hm.trans ((l2_add _ _).trans (add_le_add ((l2_add _ _).trans
      (add_le_add hP' hw.le)) (hd.le.trans hDδ)))
  rw [hprof]
  constructor
  · exact upper.trans (by nlinarith)
  · have hm := mul_le_mul_of_nonneg_left hBR hC
    nlinarith

theorem measure₀_linearKS :
    LinearKS (Measure₀ M) (4 * (1 + Real.sqrt 20) * ((2 + Real.sqrt 20) * Real.sqrt 3)) := by
  apply linearKS_of_profile (fun (m : Measure₀ M) x => m.val x) _ _ (by positivity)
  · intro m
    exact ⟨m.val.support, fun x hx => Finsupp.notMem_support_iff.mp hx⟩
  · intro _ v S h
    exact random_comparison v S (fun i _ hx => by
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hx) (h i _ hn))

end KSPaper

#print axioms KSPaper.random_comparison
#print axioms KSPaper.measure₀_linearKS

import KSNorm
import KSError

open scoped BigOperators

namespace KSPaper

variable {M : Type*} [PseudoMetricSpace M] [Nonempty M]

theorem testNorm_add_le (P : Packing M) (f g : (Σ _ : ℕ, M) → ℝ) :
    P.testNorm (f + g) ≤ P.testNorm f + P.testNorm g := by
  unfold Packing.testNorm
  change ‖WithLp.toLp 2 ((fun p : P.tests => f p.val) + (fun p : P.tests => g p.val))‖ ≤ _
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

/-- The transfer to greedy centers, together with the weighted residual bound,
for an arbitrary finite packing Q. -/
theorem packing_transfer (S : Finset M) (ν : M → ℝ) (hν : ∀ x ∈ S, 0 < ν x)
    (Q : Packing M) (P : ℕ → Finset M) (hP : ∀ l, Separated (4 * radius l) (P l))
    (budget : ∀ x ∈ S,
      (∑ l ∈ Q.scales, ∑ y ∈ ballCut S l x, ν y * slack l (P l) y) ≤ 5)
    (m : Measure₀ M) (hm : m.val.support ⊆ S) :
    ‖packingMap Q m‖ ≤ ‖packingMap ⟨Q.scales, P, hP⟩ m‖ +
      Real.sqrt 20 * Real.sqrt (energySq S ν m.val) := by
  let a := fun p : (Σ _ : ℕ, M) =>
    ∑ d ∈ P p.1, tent p.1 p.2 d * observe p.1 d m.val
  let e := fun p : (Σ _ : ℕ, M) =>
    ∑ y ∈ S, residual p.1 (P p.1) p.2 y * m.val y
  have he (p : (Σ _ : ℕ, M)) : observe p.1 p.2 m.val = (a + e) p := by
    change observe p.1 p.2 m.val = a p + e p
    simp only [a, e, observe_on _ _ _ _ hm, Finset.mul_sum, residual, approximant,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := P p.1) (t := S)]
    simp only [mul_assoc]
    ring
  have ca : Q.testNorm a ≤ ‖packingMap ⟨Q.scales, P, hP⟩ m‖ := by
    rw [packingMap_norm, Packing.testNorm_eq, Packing.testNorm_eq]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun l _ =>
      coefficient_contraction l (P l) (Q.centers l) (hP l) (Q.sep l) (fun d => observe l d m.val)
  have ce : Q.testNorm e ≤ Real.sqrt 20 * Real.sqrt (energySq S ν m.val) := by
    rw [Packing.testNorm_eq, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20)]
    exact Real.sqrt_le_sqrt (error_square_sum S ν m.val hν Q.scales P Q.centers hP Q.sep budget)
  rw [packingMap_norm, funext he]
  exact (testNorm_add_le _ _ _).trans (add_le_add ca ce)

theorem tv_le_energy (S : Finset M) (ν : M → ℝ) (hν : ∀ x ∈ S, 0 < ν x)
    (hnorm : ∑ x ∈ S, ν x = 1) (m : Measure₀ M) (hm : m.val.support ⊆ S) :
    tv m.val ≤ Real.sqrt (energySq S ν m.val) := by
  rw [tv_on _ _ hm]
  let a := fun x => |m.val x| / Real.sqrt (ν x)
  let b := fun x => Real.sqrt (ν x)
  have hm (x : M) (hx : x ∈ S) : a x * b x = |m.val x| :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hν x hx)).ne'
  have ha (x : M) (hx : x ∈ S) : a x ^ 2 = m.val x ^ 2 / ν x := by
    simp only [a, div_pow, sq_abs, Real.sq_sqrt (hν x hx).le]
  have hb (x : M) (hx : x ∈ S) : b x ^ 2 = ν x := Real.sq_sqrt (hν x hx).le
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S a b
  rw [Finset.sum_congr rfl hm, Finset.sum_congr rfl ha, Finset.sum_congr rfl hb, hnorm, mul_one] at hc
  exact Real.le_sqrt_of_sq_le hc

/-- The common packing from the paper, expressed as the supremum of its finite
truncations. It controls every measure supported by S with the same centers. -/
theorem common_packing (S : Finset M) (ν : M → ℝ) (hν : ∀ x ∈ S, 0 < ν x)
    (hnorm : ∑ x ∈ S, ν x = 1) :
    ∃ (P : ℕ → Finset M) (hP : ∀ l, Separated (4 * radius l) (P l)),
      (∀ l, P l ⊆ S) ∧
      ∀ m : Measure₀ M, m.val.support ⊆ S →
        ‖m‖ ≤ (⨆ T : Finset ℕ, ‖packingMap ⟨T, P, hP⟩ m‖) +
          Real.sqrt 20 * Real.sqrt (energySq S ν m.val) := by
  obtain ⟨P, hp, hb⟩ := accumulated_slack S ν (fun x hx => (hν x hx).le) hnorm
  let hP := fun l => (hp l).2
  refine ⟨P, hP, fun l => (hp l).1, ?_⟩
  intro m hm
  have hbdd : BddAbove (Set.range fun T : Finset ℕ => ‖packingMap ⟨T, P, hP⟩ m‖) :=
    ⟨‖m‖, fun _ ⟨T, hT⟩ => hT ▸ norm_packingMap_le ⟨T, P, hP⟩ m⟩
  have hnonneg : 0 ≤ ⨆ T : Finset ℕ, ‖packingMap ⟨T, P, hP⟩ m‖ :=
    (norm_nonneg _).trans (le_ciSup hbdd ∅)
  apply packingNorm_le
  · have htv := tv_le_energy S ν hν hnorm m hm
    have hs := Real.sqrt_nonneg (energySq S ν m.val)
    have hC : (1 : ℝ) ≤ Real.sqrt 20 := by
      exact Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  · intro Q
    exact (packing_transfer S ν hν Q P hP (fun x hx => hb Q.scales x hx) m hm).trans
      (add_le_add_left (le_ciSup hbdd Q.scales) _)

/-- Finite-scale norms of the common family are monotone in the scale set. -/
theorem packing_scales_mono (P : ℕ → Finset M) (hP : ∀ l, Separated (4 * radius l) (P l))
    (m : Measure₀ M) {T U : Finset ℕ} (h : T ⊆ U) :
    ‖packingMap ⟨T, P, hP⟩ m‖ ≤ ‖packingMap ⟨U, P, hP⟩ m‖ := by
  rw [packingMap_norm, packingMap_norm, Packing.testNorm_eq, Packing.testNorm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h (fun l _ _ =>
    Finset.sum_nonneg fun c _ => sq_nonneg _))

/-- One finite truncation suffices simultaneously, up to arbitrary positive
error, for any finite list of measures of the given spatial support. -/
theorem common_finite_test {ι : Type*} [Fintype ι] (S : Finset M) (ν : M → ℝ)
    (hν : ∀ x ∈ S, 0 < ν x) (hnorm : ∑ x ∈ S, ν x = 1)
    (v : ι → Measure₀ M) (hv : ∀ i, (v i).val.support ⊆ S) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Packing M, ∀ i,
      ‖v i‖ ≤ ‖packingMap P (v i)‖ + Real.sqrt 20 * Real.sqrt (energySq S ν (v i).val) + δ := by
  classical
  obtain ⟨P, hP, -, h⟩ := common_packing S ν hν hnorm
  have hb (i : ι) : ∃ T : Finset ℕ,
      (⨆ U : Finset ℕ, ‖packingMap ⟨U, P, hP⟩ (v i)‖) - δ <
        ‖packingMap ⟨T, P, hP⟩ (v i)‖ :=
    exists_lt_of_lt_ciSup (sub_lt_self _ hδ)
  choose T hT using hb
  let U := Finset.univ.biUnion T
  refine ⟨⟨U, P, hP⟩, fun i => ?_⟩
  have hm := packing_scales_mono P hP (v i) (T := T i) (U := U)
    (fun l hl => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hl⟩)
  linarith [h (v i) (hv i), (hT i).trans_le hm]

end KSPaper

#print axioms KSPaper.common_packing
#print axioms KSPaper.common_finite_test

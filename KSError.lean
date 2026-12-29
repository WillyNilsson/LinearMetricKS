import KSResidual

open scoped BigOperators

namespace KSPaper

variable {M : Type*} [PseudoMetricSpace M]

noncomputable def errorMass (S : Finset M) (ν : M → ℝ)
    (l : ℕ) (P : Finset M) (c : M) : ℝ :=
  ∑ y ∈ S, ν y * residual l P c y ^ 2

noncomputable def energySq (S : Finset M) (ν f : M → ℝ) : ℝ :=
  ∑ x ∈ S, f x ^ 2 / ν x

/-- Weighted Cauchy–Schwarz on the nonzero set of a residual. -/
theorem error_cauchy (S : Finset M) (ν f : M → ℝ) (hν : ∀ x ∈ S, 0 < ν x)
    (l : ℕ) (P : Finset M) (c : M) :
    (∑ x ∈ S, residual l P c x * f x) ^ 2 ≤
      ∑ x ∈ S, (if residual l P c x ≠ 0 then f x ^ 2 / ν x * errorMass S ν l P c else 0) := by
  classical
  let T := S.filter fun x => residual l P c x ≠ 0
  have ht : T ⊆ S := Finset.filter_subset _ _
  have hx (x : M) (h : x ∈ T) : 0 < ν x := hν x (ht h)
  let a := fun x => f x / Real.sqrt (ν x)
  let b := fun x => residual l P c x * Real.sqrt (ν x)
  have he (x : M) (h : x ∈ T) : a x * b x = residual l P c x * f x := by
    have hs := (Real.sqrt_pos.mpr (hx x h)).ne'
    dsimp [a, b]
    field_simp
  have ha (x : M) (h : x ∈ T) : a x ^ 2 = f x ^ 2 / ν x := by
    simp only [a, div_pow, Real.sq_sqrt (hx x h).le]
  have hb (x : M) (h : x ∈ T) : b x ^ 2 = ν x * residual l P c x ^ 2 := by
    simp only [b, mul_pow, Real.sq_sqrt (hx x h).le, mul_comm]
  have hsum : (∑ x ∈ T, residual l P c x * f x) = ∑ x ∈ S, residual l P c x * f x := by
    apply Finset.sum_subset ht
    intro x hx hxn
    have h0 : residual l P c x = 0 := by
      by_contra hn
      exact hxn (Finset.mem_filter.mpr ⟨hx, hn⟩)
    simp [h0]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq T a b
  rw [Finset.sum_congr rfl he, Finset.sum_congr rfl ha, Finset.sum_congr rfl hb, hsum] at hs
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  change _ ≤ (∑ x ∈ T, f x ^ 2 / ν x) * errorMass S ν l P c
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun x h =>
    div_nonneg (sq_nonneg _) (hx x h).le)
  exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun x hx _ =>
    mul_nonneg (hν x hx).le (sq_nonneg _))

/-- The summation and change of order in the common Hilbert estimate, for
arbitrary finite spatial support and arbitrary finite truncation of scales. -/
theorem error_square_sum (S : Finset M) (ν f : M → ℝ) (hν : ∀ x ∈ S, 0 < ν x)
    (T : Finset ℕ) (P Q : ℕ → Finset M)
    (hP : ∀ l, Separated (4 * radius l) (P l))
    (hQ : ∀ l, Separated (4 * radius l) (Q l))
    (budget : ∀ x ∈ S, (∑ l ∈ T, ∑ y ∈ ballCut S l x, ν y * slack l (P l) y) ≤ 5) :
    (∑ l ∈ T, ∑ c ∈ Q l, (∑ x ∈ S, residual l (P l) c x * f x) ^ 2) ≤
      20 * energySq S ν f := by
  classical
  let cost := fun l x => ∑ y ∈ ballCut S l x, ν y * slack l (P l) y
  let weight := fun x => f x ^ 2 / ν x
  have hw (x : M) (hx : x ∈ S) : 0 ≤ weight x := div_nonneg (sq_nonneg _) (hν x hx).le
  let term := fun l c x =>
    if residual l (P l) c x ≠ 0 then weight x * errorMass S ν l (P l) c else 0
  have hlevel (l : ℕ) (x : M) (hx : x ∈ S) :
      ∑ c ∈ Q l, term l c x ≤ weight x * (4 * cost l x) := by
    by_cases h : ∃ c ∈ Q l, residual l (P l) c x ≠ 0
    · obtain ⟨c, hc, hcx⟩ := h
      rw [Finset.sum_eq_single_of_mem c hc (fun d hd hn => by
        have hdx : ¬ residual l (P l) d x ≠ 0 := fun hdx =>
          hn (residual_unique l _ _ (hQ l) hd hc hdx hcx)
        simp [term, hdx])]
      simp only [term, ite_eq_left hcx]
      exact mul_le_mul_of_nonneg_left
        (residual_weighted_sq S ν (fun y hy => (hν y hy).le) l (P l) (hP l) c x hcx) (hw x hx)
    · rw [Finset.sum_eq_zero (fun c hc => by
        simp [term, show ¬ residual l (P l) c x ≠ 0 from fun e => h ⟨c, hc, e⟩])]
      exact mul_nonneg (hw x hx) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun y hy =>
          mul_nonneg (hν y (Finset.mem_filter.mp hy).1).le (slack_nonneg l _ (hP l) y)))
  calc
    _ ≤ ∑ l ∈ T, ∑ c ∈ Q l, ∑ x ∈ S, term l c x :=
      Finset.sum_le_sum fun l _ =>
        Finset.sum_le_sum fun c _ => error_cauchy S ν f hν l (P l) c
    _ = ∑ x ∈ S, ∑ l ∈ T, ∑ c ∈ Q l, term l c x := by
      simp only [Finset.sum_comm (s := Q _) (t := S)]
      rw [Finset.sum_comm]
    _ ≤ ∑ x ∈ S, weight x * 20 := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        _ ≤ ∑ l ∈ T, weight x * (4 * cost l x) :=
          Finset.sum_le_sum fun l _ => hlevel l x hx
        _ = weight x * (4 * ∑ l ∈ T, cost l x) := by simp only [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (budget x hx) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by norm_num))
          (hw x hx)
    _ = _ := by unfold energySq; rw [← Finset.sum_mul, mul_comm]

end KSPaper

#print axioms KSPaper.error_square_sum

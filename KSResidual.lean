import KSSlack

open scoped BigOperators

namespace KSPaper

variable {M : Type*} [PseudoMetricSpace M]

noncomputable def approximant (l : ℕ) (P : Finset M) (c y : M) : ℝ :=
  ∑ p ∈ P, tent l c p * tent l p y

noncomputable def residual (l : ℕ) (P : Finset M) (c y : M) : ℝ :=
  tent l c y - approximant l P c y

private theorem tent_zero_of_not_pos {l : ℕ} {p y : M}
    (h : ¬ 0 < tent l p y) : tent l p y = 0 :=
  le_antisymm (not_lt.mp h) (tent_nonneg _ _ _)

private theorem active_tent_sums (l : ℕ) (P : Finset M)
    (hP : Separated (4 * radius l) P) (y p : M) (hp : p ∈ P) (hpos : 0 < tent l p y) :
    ∀ f : M → ℝ, (∑ q ∈ P, f q * tent l q y) = f p * tent l p y := by
  intro f
  apply Finset.sum_eq_single_of_mem p hp
  intro q hq hne
  rw [tent_zero_of_not_pos (fun h => hne (tent_unique l P hP hq hp h hpos)), mul_zero]

/-- The error of transferring the c-tent onto kept centers is at most twice
the unfilled mass. -/
theorem residual_abs_le (l : ℕ) (P : Finset M) (hP : Separated (4 * radius l) P) (c y : M) :
    |residual l P c y| ≤ 2 * slack l P y := by
  classical
  by_cases h : ∃ p ∈ P, 0 < tent l p y
  · obtain ⟨p, hp, hpos⟩ := h
    have ha := active_tent_sums l P hP y p hp hpos (tent l c)
    have hg := active_tent_sums l P hP y p hp hpos (fun _ => 1)
    simp only [one_mul] at hg
    unfold residual approximant slack
    rw [ha, hg]
    have hd : dist p y / radius l ≤ 1 := (div_le_iff₀ (radius_pos l)).mpr
      (by simpa only [one_mul] using ((tent_pos_iff l p y).mp hpos).le)
    have hgap : 1 - tent l p y = dist p y / radius l := by
      rw [tent_deficit, min_eq_right hd]
    calc
      _ = |(tent l c y - tent l c p) + tent l c p * (1 - tent l p y)| := by
        congr 1
        ring
      _ ≤ |tent l c y - tent l c p| + |tent l c p * (1 - tent l p y)| := by
        exact abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (mul_nonneg (tent_nonneg _ _ _) (sub_nonneg.mpr (tent_le_one _ _ _)))]
        have h₁ := tent_lipschitz l c y p
        rw [dist_comm y p, ← hgap] at h₁
        have h₂ := mul_le_mul_of_nonneg_right (tent_le_one l c p)
          (sub_nonneg.mpr (tent_le_one l p y))
        linarith
  · have hz (p : M) (hp : p ∈ P) : tent l p y = 0 :=
      tent_zero_of_not_pos (fun hpos => h ⟨p, hp, hpos⟩)
    unfold residual approximant slack
    rw [Finset.sum_eq_zero (fun p hp => by rw [hz p hp, mul_zero]), sub_zero,
      Finset.sum_eq_zero hz, sub_zero, abs_of_nonneg (tent_nonneg _ _ _), mul_one]
    exact (tent_le_one _ _ _).trans (by norm_num)

/-- A nonzero residual is supported strictly inside the ball of radius 2R. -/
theorem residual_support (l : ℕ) (P : Finset M) {c y : M} (h : residual l P c y ≠ 0) :
    dist c y < 2 * radius l := by
  by_contra hn
  have hd : 2 * radius l ≤ dist c y := not_lt.mp hn
  have ht := tent_eq_zero l c y (by linarith [radius_pos l] : radius l ≤ dist c y)
  have ha : approximant l P c y = 0 := by
    unfold approximant
    apply Finset.sum_eq_zero
    intro p _
    by_cases hcp : 0 < tent l c p
    · have hcp' := (tent_pos_iff l c p).mp hcp
      have htri := dist_triangle c p y
      have hyp : radius l ≤ dist p y := by linarith
      rw [tent_eq_zero l p y hyp, mul_zero]
    · rw [tent_zero_of_not_pos hcp, zero_mul]
  exact h (by simp [residual, ht, ha])

/-- In fact the open support balls from a separated family are disjoint at
a fixed scale. This implies the paper's bound of two. -/
theorem residual_unique (l : ℕ) (P Q : Finset M) (hQ : Separated (4 * radius l) Q)
    {c d y : M} (hc : c ∈ Q) (hd : d ∈ Q)
    (hc' : residual l P c y ≠ 0) (hd' : residual l P d y ≠ 0) : c = d := by
  by_contra hn
  have hsep := hQ c hc d hd hn
  have htri := dist_triangle_right c d y
  linarith [residual_support l P hc', residual_support l P hd']

theorem residual_sq_le (l : ℕ) (P : Finset M) (hP : Separated (4 * radius l) P) (c y : M) :
    residual l P c y ^ 2 ≤ 4 * slack l P y := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (residual_abs_le l P hP c y) 2
  rw [sq_abs] at hsq
  have hg := slack_nonneg l P hP y
  have h₁ := slack_le_one l P y
  nlinarith [mul_nonneg hg (sub_nonneg.mpr h₁)]

/-- The active error has weighted square mass controlled by the local slack
budget around any point of its support. -/
theorem residual_weighted_sq (S : Finset M) (ν : M → ℝ) (hν : ∀ y ∈ S, 0 ≤ ν y)
    (l : ℕ) (P : Finset M) (hP : Separated (4 * radius l) P) (c x : M)
    (hx : residual l P c x ≠ 0) :
    ∑ y ∈ S, ν y * residual l P c y ^ 2 ≤
      4 * ∑ y ∈ ballCut S l x, ν y * slack l P y := by
  have hball (y : M) (hy : residual l P c y ≠ 0) : dist x y ≤ 6 * radius l := by
    have htri := dist_triangle_left x y c
    linarith [residual_support l P hx, residual_support l P hy, radius_pos l]
  classical
  rw [← Finset.sum_subset (Finset.filter_subset _ _ : ballCut S l x ⊆ S) (fun y hy hyn => by
    have he : residual l P c y = 0 := by
      by_contra hh
      exact hyn (Finset.mem_filter.mpr ⟨hy, hball y hh⟩)
    simp [he])]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (residual_sq_le l P hP c y)
    (hν y (Finset.mem_filter.mp hy).1)

/-- The coefficient matrix of the kept-center approximation contracts the
Euclidean square sum. -/
theorem coefficient_contraction (l : ℕ) (P Q : Finset M)
    (hP : Separated (4 * radius l) P) (hQ : Separated (4 * radius l) Q) (v : M → ℝ) :
    (∑ c ∈ Q, (∑ p ∈ P, tent l c p * v p) ^ 2) ≤ ∑ p ∈ P, v p ^ 2 := by
  classical
  have hrow (c : M) :
      (∑ p ∈ P, tent l c p * v p) ^ 2 = ∑ p ∈ P, tent l c p ^ 2 * v p ^ 2 := by
    by_cases h : ∃ p ∈ P, 0 < tent l c p
    · obtain ⟨p, hp, hp'⟩ := h
      have hz (q : M) (hq : q ∈ P) (hne : q ≠ p) : tent l c q = 0 := by
        apply tent_zero_of_not_pos
        intro hq'
        have ht (r : M) : tent l c r = tent l r c := by simp only [tent, dist_comm]
        exact hne (tent_unique l P hP hq hp (ht q ▸ hq') (ht p ▸ hp'))
      rw [Finset.sum_eq_single_of_mem p hp (fun q hq hne => by simp [hz q hq hne]),
        Finset.sum_eq_single_of_mem p hp (fun q hq hne => by simp [hz q hq hne]), mul_pow]
    · have hz (p : M) (hp : p ∈ P) := tent_zero_of_not_pos (fun hpos => h ⟨p, hp, hpos⟩)
      rw [Finset.sum_eq_zero (fun p hp => by simp [hz p hp]),
        Finset.sum_eq_zero (fun p hp => by simp [hz p hp])]
      norm_num
  simp only [hrow]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  rw [← Finset.sum_mul]
  apply mul_le_of_le_one_left (sq_nonneg _)
  apply le_trans _ (sum_tent_le_one l Q hQ p)
  apply Finset.sum_le_sum
  intro c _
  nlinarith [mul_nonneg (tent_nonneg l c p) (sub_nonneg.mpr (tent_le_one l c p))]

end KSPaper

#print axioms KSPaper.residual_abs_le
#print axioms KSPaper.residual_weighted_sq
#print axioms KSPaper.coefficient_contraction

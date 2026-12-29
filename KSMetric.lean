import KSLinear
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Nat.Log

open scoped BigOperators

namespace KSPaper

open KSSelection (avg)

/-- Binary matrices. The two translations below are entrywise addition modulo two. -/
def MatrixBits (n : ℕ) := Fin n → Fin n → Bool

instance {n : ℕ} : Fintype (MatrixBits n) := inferInstanceAs (Fintype (Fin n → Fin n → Bool))
instance {n : ℕ} : Nonempty (MatrixBits n) := ⟨fun _ _ => false⟩

def rowFlip {n : ℕ} (i : Fin n) (x : MatrixBits n) : MatrixBits n :=
  fun k j => if k = i then !(x k j) else x k j

def selectorFlip {n : ℕ} (J : Fin n → Fin n) (x : MatrixBits n) : MatrixBits n :=
  fun i j => if j = J i then !(x i j) else x i j

/-- Maximum Hamming distance of the rows. -/
def rowDistance {n : ℕ} (x y : MatrixBits n) : ℕ :=
  Finset.univ.sup (fun i : Fin n => hammingDist (x i) (y i))

theorem rowDistance_rowFlip {n : ℕ} (i : Fin n) (x : MatrixBits n) :
    rowDistance (rowFlip i x) x = n := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    simpa using (hammingDist_le_card_fintype (x := rowFlip i x k) (y := x k))
  · have h : hammingDist (rowFlip i x i) (x i) = n := by
      unfold hammingDist
      have hf : (Finset.univ.filter (fun j => rowFlip i x i j ≠ x i j)) = Finset.univ := by
        apply Finset.filter_true_of_mem
        intro j _
        unfold rowFlip
        rw [ite_eq_left rfl]
        cases x i j <;> decide
      rw [hf, Finset.card_univ, Fintype.card_fin]
    unfold rowDistance
    calc
      n = hammingDist (rowFlip i x i) (x i) := h.symm
      _ ≤ _ := Finset.le_sup (f := fun k : Fin n => hammingDist (rowFlip i x k) (x k)) (Finset.mem_univ i)

theorem rowDistance_selectorFlip {n : ℕ} (hn : 0 < n) (J : Fin n → Fin n)
    (x : MatrixBits n) : rowDistance (selectorFlip J x) x = 1 := by
  have h (i : Fin n) : hammingDist (selectorFlip J x i) (x i) = 1 := by
    unfold hammingDist
    have hf : (Finset.univ.filter (fun j => selectorFlip J x i j ≠ x i j)) = {J i} := by
      apply Finset.ext
      intro j
      rw [Finset.mem_filter, Finset.mem_singleton]
      by_cases hj : j = J i
      · subst j
        cases hb : x i (J i) <;> simp [selectorFlip, hb]
      · simp [selectorFlip, hj]
    rw [hf, Finset.card_singleton]
  apply le_antisymm
  · exact Finset.sup_le (fun i _ => (h i).le)
  · let i : Fin n := ⟨0, hn⟩
    rw [← h i]
    exact Finset.le_sup (f := fun k : Fin n =>
      hammingDist (selectorFlip J x k) (x k)) (Finset.mem_univ i)

noncomputable instance {n : ℕ} : MetricSpace (MatrixBits n) where
  dist x y := rowDistance x y
  dist_self x := by simp [rowDistance]
  dist_comm x y := by unfold rowDistance; simp only [hammingDist_comm]
  dist_triangle x y z := by
    exact_mod_cast (show rowDistance x z ≤ rowDistance x y + rowDistance y z from
      Finset.sup_le fun i hi => (hammingDist_triangle _ _ _).trans
        (Nat.add_le_add (Finset.le_sup (f := fun k => hammingDist (x k) (y k)) hi)
          (Finset.le_sup (f := fun k => hammingDist (y k) (z k)) hi)))
  eq_of_dist_eq_zero {x y} h := by
    have h' : rowDistance x y = 0 := by exact_mod_cast h
    funext i
    apply eq_of_hammingDist_eq_zero
    apply Nat.eq_zero_of_le_zero
    exact (Finset.le_sup (f := fun k => hammingDist (x k) (y k))
      (Finset.mem_univ i)).trans h'.le

theorem dist_rowFlip {n : ℕ} (i : Fin n) (x : MatrixBits n) :
    dist (rowFlip i x) x = n := by
  change (rowDistance (rowFlip i x) x : ℝ) = n
  exact_mod_cast rowDistance_rowFlip i x

theorem dist_selectorFlip {n : ℕ} (hn : 0 < n) (J : Fin n → Fin n) (x : MatrixBits n) :
    dist (selectorFlip J x) x = 1 := by
  change (rowDistance (selectorFlip J x) x : ℝ) = 1
  exact_mod_cast rowDistance_selectorFlip hn J x

/-- Average displacement of the row translations. -/
noncomputable def rowAverage {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (F : MatrixBits n → E) : ℝ :=
  avg (fun i : Fin n => avg (fun x => ‖F (rowFlip i x) - F x‖))

/-- Average displacement of the translations with one independent choice per row. -/
noncomputable def selectorAverage {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (F : MatrixBits n → E) : ℝ :=
  avg (fun x => avg (fun J : Fin n → Fin n => ‖F (selectorFlip J x) - F x‖))

def MetricKS (E : Type*) [NormedAddCommGroup E] (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∀ F : MatrixBits n → E,
    rowAverage F ≤ C * selectorAverage F

/-- Applying the point-mass distance bounds to the two translation families and
taking the actual finite averages gives the claimed finite witness. -/
theorem metric_witness {E : Type*} [NormedAddCommGroup E] {n : ℕ} (hn : 0 < n)
    (F : MatrixBits n → E)
    (far : ∀ x y, dist x y = n → Real.sqrt (1 + Nat.log 2 n) ≤ ‖F x - F y‖)
    (near : ∀ x y, dist x y = 1 → ‖F x - F y‖ ≤ 2) :
    Real.sqrt (1 + Nat.log 2 n) ≤ rowAverage F ∧ selectorAverage F ≤ 2 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · unfold rowAverage
    rw [← avg_constant (Ω := Fin n) (Real.sqrt _)]
    apply avg_mono
    intro i
    rw [← avg_constant (Ω := MatrixBits n) (Real.sqrt _)]
    exact avg_mono fun x => far _ _ (dist_rowFlip i x)
  · unfold selectorAverage
    rw [← avg_constant (Ω := MatrixBits n) (2 : ℝ)]
    apply avg_mono
    intro x
    rw [← avg_constant (Ω := Fin n → Fin n) (2 : ℝ)]
    exact avg_mono fun J => near _ _ (dist_selectorFlip hn J x)

/-- A family with these displacement bounds in one space rules out a uniform
metric KS constant. It suffices to test even powers of two. -/
theorem not_metricKS_of_witnesses {E : Type*} [NormedAddCommGroup E]
    (witnesses : ∀ n : ℕ, 0 < n → Even n → ∃ F : MatrixBits n → E,
      Real.sqrt (1 + Nat.log 2 n) ≤ rowAverage F ∧ selectorAverage F ≤ 2) :
    ¬ ∃ C, MetricKS E C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * max C 0) ^ 2)
  let n := 2 ^ (k + 1)
  have hn : 0 < n := by dsimp [n]; positivity
  have he : Even n := by
    dsimp [n]
    rw [pow_succ]
    exact ⟨2 ^ k, by ring⟩
  obtain ⟨F, hF, hsel⟩ := witnesses n hn he
  have hsel_nonneg : 0 ≤ selectorAverage F := by
    unfold selectorAverage
    rw [← avg_constant (Ω := MatrixBits n) 0]
    apply avg_mono
    intro x
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [← avg_constant (Ω := Fin n → Fin n) 0]
    exact avg_mono fun _ => norm_nonneg _
  have bound := hF.trans ((hC n hn he F).trans
    ((mul_le_mul_of_nonneg_right (le_max_left C 0) hsel_nonneg).trans
      (mul_le_mul_of_nonneg_left hsel (le_max_right C 0))))
  have hlog : Nat.log 2 n = k + 1 := Nat.log_pow (by decide) _
  rw [hlog, Nat.cast_add, Nat.cast_one, mul_comm] at bound
  have hroot := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ((k : ℝ) + 1) by positivity)
  have hb := mul_self_le_mul_self (Real.sqrt_nonneg _) bound
  nlinarith

end KSPaper

#print axioms KSPaper.dist_rowFlip
#print axioms KSPaper.dist_selectorFlip
#print axioms KSPaper.metric_witness
#print axioms KSPaper.not_metricKS_of_witnesses

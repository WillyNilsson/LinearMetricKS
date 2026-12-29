import KSAnnularWeights

open scoped BigOperators
open UniformSpace

namespace KSPaper

variable {M : Type*} [PseudoMetricSpace M] [Nonempty M]

/-- The basis atom in the packing completion. -/
noncomputable def basedAtom (o x : M) : Completion (Measure₀ M) :=
  (atom x o : Measure₀ M)

theorem basedAtom_norm_sub (o x y : M) :
    ‖basedAtom o x - basedAtom o y‖ = ‖atom x y‖ := by
  unfold basedAtom
  rw [← Completion.coe_sub, Completion.norm_coe, atom_sub]

private noncomputable def liftHeight (o x : M) : ℝ := max 1 ‖basedAtom o x‖

private theorem liftHeight_ge_one (o x : M) : 1 ≤ liftHeight o x := le_max_left _ _

private theorem liftHeight_le_annularRadius (o x : M) :
    ‖atom x o‖ ≤ annularRadius (annularIndex (liftHeight o x)) := by
  have hh : ‖atom x o‖ ≤ liftHeight o x := by
    unfold liftHeight basedAtom
    rw [Completion.norm_coe]
    exact le_max_right _ _
  exact hh.trans (annularIndex_range (liftHeight_ge_one o x)).2.le

private theorem liftHeight_le_next_annularRadius (o x : M) :
    ‖atom x o‖ ≤ annularRadius (annularIndex (liftHeight o x) + 1) :=
  (liftHeight_le_annularRadius o x).trans
    (dyadicLevel_mono (Nat.le_succ (annularIndex (liftHeight o x) + 1)))

/-- The two annular components carrying the height-interpolated atom. At the
origin the atom is zero, so using height one gives the zero lift. -/
noncomputable def annularLift (o x : M) : SchurSum o :=
  let j := annularIndex (liftHeight o x)
  let t := annularFraction (liftHeight o x)
  (1 - t) • lp.single (E := fun k => annulus o k) 1 j
    ⟨basedAtom o x, atom_mem_annulus o x j (liftHeight_le_annularRadius o x)⟩ +
  t • lp.single (E := fun k => annulus o k) 1 (j + 1)
    ⟨basedAtom o x, atom_mem_annulus o x (j + 1) (liftHeight_le_next_annularRadius o x)⟩

private theorem single_val (o : M) (j i : ℕ) (u : annulus o j) :
    ((lp.single (E := fun k => annulus o k) 1 j u) i).val =
      (lp.single (E := fun _ : ℕ => ℝ) 1 j 1) i • u.val := by
  by_cases h : i = j
  · subst i; simp
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h]
    simp

theorem annularLift_apply (o x : M) (i : ℕ) :
    ((annularLift o x) i).val = (annularWeights (liftHeight o x)) i • basedAtom o x := by
  unfold annularLift annularWeights annularBlend
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Submodule.coe_add,
    Submodule.coe_smul, single_val, smul_smul, ← add_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- Forgetting the component subspace preserves the ℓ₁ norm. -/
noncomputable def forgetAnnuli (o : M) :
    SchurSum o →ₗᵢ[ℝ] lp (fun _ : ℕ => Completion (Measure₀ M)) 1 where
  toFun w := ⟨fun i => (w i).val, memℓp_gen (by
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact (l1_hasSum_norm w).summable)⟩
  map_add' x y := Subtype.ext (funext fun i => rfl)
  map_smul' c w := Subtype.ext (funext fun i => rfl)
  norm_map' w := by
    exact (l1_hasSum_norm _).unique (l1_hasSum_norm w)

private noncomputable def weighted {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a : AnnularWeights) (z : Z) : lp (fun _ : ℕ => Z) 1 :=
  ⟨fun i => a i • z, memℓp_gen (by
    simp only [ENNReal.toReal_one, Real.rpow_one, norm_smul]
    exact (l1_hasSum_norm a).summable.mul_right _)⟩

private theorem weighted_norm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a : AnnularWeights) (z : Z) : ‖weighted a z‖ = ‖a‖ * ‖z‖ := by
  rw [l1_norm]
  change (∑' i, ‖a i • z‖) = _
  simp_rw [norm_smul]
  rw [(l1_hasSum_norm a).summable.tsum_mul_right, (l1_hasSum_norm a).tsum_eq]

private theorem weighted_sub_bound {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a b : AnnularWeights) (x y : Z) :
    ‖weighted a x - weighted b y‖ ≤ ‖a‖ * ‖x - y‖ + ‖a - b‖ * ‖y‖ := by
  have he : weighted a x - weighted b y = weighted a (x - y) + weighted (a - b) y := by
    ext i
    change a i • x - b i • y = a i • (x - y) + (a i - b i) • y
    simp only [smul_sub, sub_smul]
    abel
  rw [he, ← weighted_norm a (x - y), ← weighted_norm (a - b) y]
  exact norm_add_le _ _

private theorem forgetAnnuli_lift (o x : M) :
    forgetAnnuli o (annularLift o x) = weighted (annularWeights (liftHeight o x)) (basedAtom o x) := by
  ext i
  exact annularLift_apply o x i

/-- Summing the annular coordinates in the packing completion is contractive. -/
noncomputable def collapseAnnuli (o : M) : SchurSum o →L[ℝ] Completion (Measure₀ M) :=
  (lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := Completion (Measure₀ M))).comp (forgetAnnuli o).toContinuousLinearMap

theorem collapseAnnuli_norm_le (o : M) (w : SchurSum o) :
    ‖collapseAnnuli o w‖ ≤ ‖w‖ := by
  change ‖∑' i, forgetAnnuli o w i‖ ≤ ‖w‖
  exact (lp.norm_tsum_le (forgetAnnuli o w)).trans_eq ((forgetAnnuli o).norm_map w)

theorem collapseAnnuli_lift (o x : M) :
    collapseAnnuli o (annularLift o x) = basedAtom o x := by
  change (∑' i, forgetAnnuli o (annularLift o x) i) = _
  rw [forgetAnnuli_lift]
  let a := annularWeights (liftHeight o x)
  change (∑' i, a i • basedAtom o x) = _
  rw [(l1_hasSum_norm a).summable.of_norm.tsum_smul_const, annularWeights_sum, one_smul]

private theorem liftHeight_dist_le (o x y : M) :
    |liftHeight o x - liftHeight o y| ≤ ‖basedAtom o x - basedAtom o y‖ := by
  unfold liftHeight
  simp only [max_comm (1 : ℝ)]
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)

/-- The annular interpolation changes distances by at most the factor five
in the manuscript. -/
theorem annularLift_bounds (o x y : M) :
    ‖atom x y‖ ≤ ‖annularLift o x - annularLift o y‖ ∧
      ‖annularLift o x - annularLift o y‖ ≤ 5 * ‖atom x y‖ := by
  constructor
  · have hh := collapseAnnuli_norm_le o (annularLift o x - annularLift o y)
    rw [map_sub, collapseAnnuli_lift, collapseAnnuli_lift, basedAtom_norm_sub] at hh
    exact hh
  · suffices upper : ∀ a b : M, liftHeight o b ≤ liftHeight o a →
        ‖annularLift o a - annularLift o b‖ ≤ 5 * ‖basedAtom o a - basedAtom o b‖ by
      rw [← basedAtom_norm_sub o x y]
      rcases le_total (liftHeight o y) (liftHeight o x) with h | h
      · exact upper x y h
      · simpa only [norm_sub_rev] using upper y x h
    intro x y h
    let a := annularWeights (liftHeight o x)
    let b := annularWeights (liftHeight o y)
    have h₁ : ‖a‖ * ‖basedAtom o x - basedAtom o y‖ ≤
        ‖basedAtom o x - basedAtom o y‖ := by
      exact mul_le_of_le_one_left (norm_nonneg _) (annularWeights_norm_le_one (liftHeight_ge_one _ _))
    have h₂ : ‖a - b‖ * ‖basedAtom o y‖ ≤ 4 * ‖basedAtom o x - basedAtom o y‖ := by
      rw [mul_comm]
      have hbound := mul_le_mul_of_nonneg_right
        (le_max_right 1 ‖basedAtom o y‖) (norm_nonneg (a - b))
      exact hbound.trans ((annularWeights_weighted_dist (liftHeight_ge_one o y) h).trans
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (liftHeight_dist_le o x y)) (by norm_num)))
    rw [← (forgetAnnuli o).norm_map, map_sub, forgetAnnuli_lift, forgetAnnuli_lift]
    exact (weighted_sub_bound a b _ _).trans (by linarith)

omit [Nonempty M] in
theorem norm_atom_le_dist_bound (x y : M) :
    ‖atom x y‖ ≤ max 2 (Real.sqrt (8 / 3) * dist x y) := by
  apply packingNorm_le
  · by_cases h : x = y
    · rw [h]; simp [atom, tv]
    · rw [tv_atom h]; exact le_max_left _ _
  · intro P
    rw [packingMap_atom]
    exact (P.atomTest_le _ _).trans (le_max_right _ _)

end KSPaper

#print axioms KSPaper.collapseAnnuli_lift
#print axioms KSPaper.annularLift_bounds

import YangMillsMassGap.G5B_SU2Haar

/-! # The Haar measure of SU(2) as an integral over a ball

A point `x ≠ 0` of `ℝ⁴` gives the element `pt x` of SU(2) with the coordinates `x / |x|`. The image of the uniform measure on the unit ball is invariant under SU(2), so it is the Haar measure (`haar_ball`). Three of the four coordinates may be stretched by `1 / s` (`haar_scaled`). This is the form in which the limit of weak coupling can be taken without charts. -/

set_option autoImplicit false
open MeasureTheory Measure YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped ENNReal
open YangMillsMassGap.G5A.UGroup (su2)
noncomputable section
namespace YMGap.Ball

local instance : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℂ) := borel _
local instance : BorelSpace (Matrix (Fin 2) (Fin 2) ℂ) := ⟨rfl⟩

/-- The quaternion with the coordinates `x` as a matrix. -/
def mat (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![⟨x 0, x 1⟩, ⟨-x 2, x 3⟩; ⟨x 2, x 3⟩, ⟨x 0, -x 1⟩]

def r2 (x : Fin 4 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

lemma r2_nonneg (x : Fin 4 → ℝ) : 0 ≤ r2 x := by unfold r2; positivity

lemma r2_cont : Continuous r2 := by unfold r2; fun_prop

lemma r2_zero {x : Fin 4 → ℝ} (h : r2 x = 0) : x = 0 := by
  unfold r2 at h
  have a0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have a1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have a2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have a3 : x 3 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  funext i; fin_cases i <;> assumption

lemma mat_cont : Continuous mat := by
  have c : ∀ f g : (Fin 4 → ℝ) → ℝ, Continuous f → Continuous g → Continuous fun x => (⟨f x, g x⟩ : ℂ) := fun f g hf hg => by
    have e : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := funext fun x => by
      apply Complex.ext <;> simp
    rw [e]; fun_prop
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact c _ _ (continuous_apply 0) (continuous_apply 1)
  · exact c _ _ (continuous_apply 2).neg (continuous_apply 3)
  · exact c _ _ (continuous_apply 2) (continuous_apply 3)
  · exact c _ _ (continuous_apply 0) (continuous_apply 1).neg

lemma mat_mem {x : Fin 4 → ℝ} (h : r2 x = 1) : mat x ∈ su2.carrier := by
  unfold r2 at h
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  · rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [mat] <;> nlinarith

lemma exists_mat (g : su2.carrier) : ∃ y, r2 y = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) = mat y := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.1 g.2
  set A := (g : Matrix (Fin 2) (Fin 2) ℂ) with hA
  have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.1 hu
  have h2 : star A = A.adjugate := by
    calc star A = star A * (A * A.adjugate) := by rw [Matrix.mul_adjugate, hd, one_smul, mul_one]
      _ = A.adjugate := by rw [← mul_assoc, h1, one_mul]
  have e00 := congrFun (congrFun h2 0) 0
  have e10 := congrFun (congrFun h2 1) 0
  rw [Matrix.adjugate_fin_two] at e00 e10
  simp [Matrix.star_apply] at e00 e10
  have r : A 0 1 = -(starRingEnd ℂ) (A 1 0) := by
    have := congrArg (starRingEnd ℂ) e10
    simpa using this
  have d : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hd
  refine ⟨![(A 0 0).re, (A 0 0).im, (A 1 0).re, (A 1 0).im], ?_, ?_⟩
  · rw [← e00, r] at d
    have := congrArg Complex.re d
    simp at this
    simp [r2]; nlinarith
  · ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · show A 0 1 = _
      rw [r]; apply Complex.ext <;> simp [mat]
    · rfl
    · show A 1 1 = _
      rw [← e00]; apply Complex.ext <;> simp [mat]

/-- Multiplication by a quaternion from the left. -/
def lef (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![y 0, -y 1, -y 2, -y 3; y 1, y 0, y 3, -y 2; y 2, -y 3, y 0, y 1; y 3, y 2, -y 1, y 0]

lemma lef_det (y : Fin 4 → ℝ) : (lef y).det = r2 y ^ 2 := by
  unfold lef r2
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

lemma lef_apply (y x : Fin 4 → ℝ) : Matrix.toLin' (lef y) x = ![y 0 * x 0 - y 1 * x 1 - y 2 * x 2 - y 3 * x 3, y 1 * x 0 + y 0 * x 1 + y 3 * x 2 - y 2 * x 3, y 2 * x 0 - y 3 * x 1 + y 0 * x 2 + y 1 * x 3, y 3 * x 0 + y 2 * x 1 - y 1 * x 2 + y 0 * x 3] := by
  rw [Matrix.toLin'_apply]
  funext i
  fin_cases i <;> simp [lef, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma lef_r2 (y x : Fin 4 → ℝ) : r2 (Matrix.toLin' (lef y) x) = r2 y * r2 x := by
  rw [lef_apply]; simp [r2]; ring

lemma lef_mat (y x : Fin 4 → ℝ) : mat (Matrix.toLin' (lef y) x) = mat y * mat x := by
  rw [lef_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma mat_smul (c : ℝ) (x : Fin 4 → ℝ) : mat (c • x) = (c : ℂ) • mat x := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat]

lemma r2_smul (c : ℝ) (x : Fin 4 → ℝ) : r2 (c • x) = c ^ 2 * r2 x := by simp [r2]; ring

lemma r2_unit {x : Fin 4 → ℝ} (h : r2 x ≠ 0) : r2 ((√(r2 x))⁻¹ • x) = 1 := by
  rw [r2_smul, inv_pow, Real.sq_sqrt (r2_nonneg x), inv_mul_cancel₀ h]

/-- The element of SU(2) in the direction of `x`. -/
def pt (x : Fin 4 → ℝ) : su2.carrier := if h : r2 x ≠ 0 then ⟨mat ((√(r2 x))⁻¹ • x), mat_mem (r2_unit h)⟩ else 1

lemma pt_coe {x : Fin 4 → ℝ} (h : r2 x ≠ 0) : (pt x : Matrix (Fin 2) (Fin 2) ℂ) = mat ((√(r2 x))⁻¹ • x) := by rw [pt, dif_pos h]

lemma r2_set : MeasurableSet {x : Fin 4 → ℝ | r2 x ≠ 0} := (r2_cont.measurable (measurableSet_singleton 0)).compl

lemma pt_meas : Measurable pt := by
  have h : Measurable fun x => (pt x : Matrix (Fin 2) (Fin 2) ℂ) := by
    have e : (fun x => (pt x : Matrix (Fin 2) (Fin 2) ℂ)) = fun x => if r2 x ≠ 0 then mat ((√(r2 x))⁻¹ • x) else 1 := funext fun x => by
      split_ifs with h
      · exact pt_coe h
      · rw [pt, dif_neg h]; rfl
    rw [e]
    refine Measurable.ite r2_set ?_ measurable_const
    exact mat_cont.measurable.comp ((r2_cont.measurable.sqrt.inv).smul measurable_id)
  have b : Topology.IsEmbedding (Subtype.val : su2.carrier → Matrix (Fin 2) (Fin 2) ℂ) := Topology.IsEmbedding.subtypeVal
  have hc : Topology.IsClosedEmbedding (Subtype.val : su2.carrier → Matrix (Fin 2) (Fin 2) ℂ) := ⟨b, by rw [Subtype.range_coe]; exact su2.isClosed'⟩
  exact hc.measurableEmbedding.measurable_comp_iff.1 h

/-- The unit ball. -/
def ball : Set (Fin 4 → ℝ) := {x | r2 x < 1}

lemma ball_meas : MeasurableSet ball := (isOpen_lt r2_cont continuous_const).measurableSet

lemma ball_pos : 0 < volume ball := (isOpen_lt r2_cont continuous_const).measure_pos _ ⟨0, by show r2 0 < 1; simp [r2]⟩

lemma ball_sub : ball ⊆ Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
  intro x hx i _
  have h : r2 x < 1 := hx
  unfold r2 at h
  have : x i ^ 2 ≤ 1 := by
    fin_cases i
    · show x 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    · show x 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
    · show x 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
    · show x 3 ^ 2 ≤ 1; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact ⟨by nlinarith, by nlinarith⟩

lemma ball_fin : volume ball ≠ ∞ := (lt_of_le_of_lt (measure_mono ball_sub) (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne

/-- **The Haar measure of SU(2) is the image of the uniform measure on the ball.** -/
theorem haar_ball : haarG su2 = (volume ball)⁻¹ • (volume.restrict ball).map pt := by
  symm
  set ν := (volume ball)⁻¹ • (volume.restrict ball).map pt with hν
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.smul_apply, Measure.map_apply pt_meas MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel ball_pos.ne' ball_fin]⟩
  have : IsMulLeftInvariant ν := ⟨fun g => by
    obtain ⟨y, y1, hy⟩ := exists_mat g
    have dt : (lef y).det = 1 := by rw [lef_det, y1, one_pow]
    have vp : (volume : Measure (Fin 4 → ℝ)).map (Matrix.toLin' (lef y)) = volume := by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [dt]; exact one_ne_zero), dt]; simp
    have lm : Measurable (Matrix.toLin' (lef y)) := (LinearMap.continuous_of_finiteDimensional _).measurable
    have pre : Matrix.toLin' (lef y) ⁻¹' ball = ball := by ext x; show r2 _ < 1 ↔ r2 x < 1; rw [lef_r2, y1, one_mul]
    have rp : (volume.restrict ball).map (Matrix.toLin' (lef y)) = volume.restrict ball := by
      conv_rhs => rw [← vp, Measure.restrict_map lm ball_meas, pre]
    have gm : Measurable fun h : su2.carrier => g * h := (continuous_const_mul g).measurable
    rw [hν, Measure.map_smul, Measure.map_map gm pt_meas]
    congr 1
    conv_rhs => rw [← rp, Measure.map_map pt_meas lm]
    refine Measure.map_congr (ae_restrict_of_ae ?_)
    have z : ∀ᵐ x : Fin 4 → ℝ, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [z] with x hx
    have hx' : r2 x ≠ 0 := fun h => hx (r2_zero h)
    have q : r2 (Matrix.toLin' (lef y) x) = r2 x := by rw [lef_r2, y1, one_mul]
    refine Subtype.ext ?_
    show (g : Matrix (Fin 2) (Fin 2) ℂ) * (pt x : Matrix (Fin 2) (Fin 2) ℂ) = (pt (Matrix.toLin' (lef y) x) : Matrix (Fin 2) (Fin 2) ℂ)
    rw [pt_coe hx', pt_coe (by rw [q]; exact hx'), q, hy, ← map_smul, lef_mat]⟩
  exact eq_haarSU2 ν

/-- The last three coordinates times `s`. -/
def squeeze (s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0, s * x 1, s * x 2, s * x 3]

lemma squeeze_cont (s : ℝ) : Continuous (squeeze s) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_const.mul (continuous_apply 1)
  · exact continuous_const.mul (continuous_apply 2)
  · exact continuous_const.mul (continuous_apply 3)

/-- **The Haar measure of SU(2) with three stretched coordinates.** -/
theorem haar_scaled {s : ℝ} (s0 : 0 < s) : haarG su2 = (ENNReal.ofReal (s ^ 3) * (volume ball)⁻¹) • (volume.restrict (squeeze s ⁻¹' ball)).map (fun x => pt (squeeze s x)) := by
  have dt : (Matrix.diagonal ![1, s, s, s]).det = s ^ 3 := by rw [Matrix.det_diagonal]; simp [Fin.prod_univ_four]; ring
  have e : (Matrix.toLin' (Matrix.diagonal ![1, s, s, s]) : (Fin 4 → ℝ) → Fin 4 → ℝ) = squeeze s := by
    funext x i
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [squeeze]
  have v := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := Matrix.diagonal ![1, s, s, s]) (by rw [dt]; positivity)
  rw [e, dt, abs_of_pos (by positivity)] at v
  have sm := (squeeze_cont s).measurable
  have v' : (volume : Measure (Fin 4 → ℝ)) = ENNReal.ofReal (s ^ 3) • volume.map (squeeze s) := by
    rw [v, smul_smul, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  have w : (volume.restrict ball).map pt = ENNReal.ofReal (s ^ 3) • (volume.restrict (squeeze s ⁻¹' ball)).map (fun x => pt (squeeze s x)) := by
    conv_lhs => rw [v']
    rw [Measure.restrict_smul, Measure.map_smul, Measure.restrict_map sm ball_meas, Measure.map_map pt_meas sm]; rfl
  rw [haar_ball, w, smul_smul, mul_comm]

end YMGap.Ball
end
#print axioms YMGap.Ball.haar_ball
#print axioms YMGap.Ball.haar_scaled

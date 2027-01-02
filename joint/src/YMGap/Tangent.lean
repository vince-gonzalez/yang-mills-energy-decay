import YMGap.Ball
import YangMillsMassGap.G5C_Reflection

/-! # Small elements of SU(2)

`gap U = 1 - Re tr U / 2` is a quarter of the squared distance of `U` from 1. A family `U s` has the tangent `y` if `(U s - 1) / s` tends to the matrix of `(0, y)`. Tangents add for products, and then `gap (U s) / s ^ 2` tends to `|y| ^ 2 / 2`. -/

set_option autoImplicit false
open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open YangMillsMassGap.G5A.UGroup (su2)
noncomputable section
namespace YMGap.Ball

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- `1 - Re tr U / 2`. -/
def gap (U : su2.carrier) : ℝ := 1 - (Matrix.trace (U : M2)).re / 2

/-- The size of a matrix. -/
def nf (A : M2) : ℝ := ‖(WithLp.toLp 2 fun p : Fin 2 × Fin 2 => A p.1 p.2 : EuclideanSpace ℂ (Fin 2 × Fin 2))‖

lemma nf_sq (A : M2) : nf A ^ 2 = ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
  unfold nf
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]; ring

lemma nf_nonneg (A : M2) : 0 ≤ nf A := norm_nonneg _

lemma nf_add (A B : M2) : nf (A + B) ≤ nf A + nf B :=
  norm_add_le (WithLp.toLp 2 fun p : Fin 2 × Fin 2 => A p.1 p.2 : EuclideanSpace ℂ (Fin 2 × Fin 2)) (WithLp.toLp 2 fun p : Fin 2 × Fin 2 => B p.1 p.2)

lemma nf_tr (A : M2) : nf A ^ 2 = (Matrix.trace (star A * A)).re := by
  rw [nf_sq]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.add_re, Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma nf_mul (U : su2.carrier) (A : M2) : nf ((U : M2) * A) = nf A := by
  refine (pow_left_inj₀ (nf_nonneg _) (nf_nonneg _) two_ne_zero).1 ?_
  rw [nf_tr, nf_tr, star_mul, mul_assoc, ← mul_assoc (star (U : M2)), su2.star_mul_self, one_mul]

/-- The distance from 1. -/
def far (U : su2.carrier) : ℝ := nf ((U : M2) - 1)

lemma far_nonneg (U : su2.carrier) : 0 ≤ far U := nf_nonneg _

lemma far_one : far 1 = 0 := by
  unfold far
  have : ((1 : su2.carrier) : M2) - 1 = 0 := sub_self _
  rw [this]
  have := nf_sq 0
  simp at this; exact this

lemma far_mul (U V : su2.carrier) : far (U * V) ≤ far U + far V := by
  have e : ((U * V : su2.carrier) : M2) - 1 = (U : M2) * ((V : M2) - 1) + ((U : M2) - 1) := by
    show (U : M2) * (V : M2) - 1 = _
    rw [mul_sub, mul_one]; abel
  unfold far
  rw [e]
  refine (nf_add _ _).trans ?_
  rw [nf_mul]; linarith

lemma nf_neg (A : M2) : nf (-A) = nf A := by
  refine (pow_left_inj₀ (nf_nonneg _) (nf_nonneg _) two_ne_zero).1 ?_
  rw [nf_tr, nf_tr]; simp

lemma far_inv (U : su2.carrier) : far U⁻¹ = far U := by
  have e : (U : M2) * (((U⁻¹ : su2.carrier) : M2) - 1) = -((U : M2) - 1) := by
    have : (U : M2) * ((U⁻¹ : su2.carrier) : M2) = 1 := su2.mul_star_self U
    rw [mul_sub, this, mul_one]; abel
  unfold far
  rw [← nf_mul U, e, nf_neg]

lemma gap_far (U : su2.carrier) : gap U = far U ^ 2 / 4 := by
  unfold far gap
  rw [nf_tr]
  have e : star ((U : M2) - 1) * ((U : M2) - 1) = 1 - star (U : M2) - (U : M2) + 1 := by
    rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, su2.star_mul_self, one_mul, mul_one, mul_one]; abel
  rw [e]
  have t : (Matrix.trace (star (U : M2))).re = (Matrix.trace (U : M2)).re := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]; simp
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one]
  simp only [Complex.add_re, Complex.sub_re, t]
  norm_num
  ring

lemma gap_nonneg (U : su2.carrier) : 0 ≤ gap U := by rw [gap_far]; positivity

lemma gap_cont : Continuous gap := continuous_const.sub ((Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)).div_const _)

/-! ## Tangents -/

/-- The matrix of `(0, y)`. -/
def im (y : Fin 3 → ℝ) : M2 := mat ![0, y 0, y 1, y 2]

lemma im_add (y z : Fin 3 → ℝ) : im (y + z) = im y + im z := by
  unfold im mat
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

lemma im_neg (y : Fin 3 → ℝ) : im (-y) = -im y := by
  unfold im mat
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

section Family
variable {α : Type} {l : Filter α} {s : α → ℝ}

/-- `U a` leaves 1 in the direction `y` at the speed `s a`, along the filter `l`. -/
def Tan (l : Filter α) (s : α → ℝ) (U : α → su2.carrier) (y : Fin 3 → ℝ) : Prop := Tendsto (fun a => (((s a)⁻¹ : ℝ) : ℂ) • ((U a : M2) - 1)) l (𝓝 (im y))

lemma Tan.lim (hs : Tendsto s l (𝓝[>] 0)) {U : α → su2.carrier} {y : Fin 3 → ℝ} (h : Tan l s U y) : Tendsto (fun a => (U a : M2)) l (𝓝 1) := by
  have a : Tendsto (fun a => ((s a : ℝ) : ℂ)) l (𝓝 0) := by
    have : Tendsto (fun s : ℝ => ((s : ℝ) : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal).tendsto 0
    rw [Complex.ofReal_zero] at this
    exact this.comp (hs.mono_right nhdsWithin_le_nhds)
  have b := (a.smul h).add_const (1 : M2)
  rw [zero_smul, zero_add] at b
  refine b.congr' ?_
  filter_upwards [hs.eventually self_mem_nhdsWithin] with a ha
  have hs' : ((s a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < s a from ha).ne'
  rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hs', one_smul, sub_add_cancel]

lemma Tan.mul (hs : Tendsto s l (𝓝[>] 0)) {U V : α → su2.carrier} {y z : Fin 3 → ℝ} (hU : Tan l s U y) (hV : Tan l s V z) : Tan l s (fun a => U a * V a) (y + z) := by
  have a := (Filter.Tendsto.mul hU (hV.lim hs)).add hV
  rw [mul_one, ← im_add] at a
  refine a.congr fun a => ?_
  show _ = (((s a)⁻¹ : ℝ) : ℂ) • ((U a : M2) * (V a : M2) - 1)
  rw [Matrix.smul_mul, ← smul_add, sub_mul, one_mul]; congr 1; abel

lemma Tan.inv (hs : Tendsto s l (𝓝[>] 0)) {U : α → su2.carrier} {y : Fin 3 → ℝ} (h : Tan l s U y) : Tan l s (fun a => (U a)⁻¹) (-y) := by
  have st : Tendsto (fun a => star (U a : M2)) l (𝓝 (star 1)) := (continuous_star.tendsto _).comp (h.lim hs)
  have a := (Filter.Tendsto.mul st h).neg
  rw [star_one, one_mul, ← im_neg] at a
  refine a.congr fun a => ?_
  show _ = (((s a)⁻¹ : ℝ) : ℂ) • (star (U a : M2) - 1)
  rw [Matrix.mul_smul, mul_sub, su2.star_mul_self, mul_one, ← smul_neg, neg_sub]

lemma Tan.one : Tan l s (fun _ => 1) 0 := by
  have e : im 0 = 0 := by unfold im mat; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  unfold Tan
  rw [e]
  refine tendsto_const_nhds.congr fun a => ?_
  show (0 : M2) = (((s a)⁻¹ : ℝ) : ℂ) • ((1 : M2) - 1)
  rw [sub_self, smul_zero]

lemma nf_cont : Continuous nf := by
  have : Continuous fun A : M2 => (WithLp.toLp 2 fun p : Fin 2 × Fin 2 => A p.1 p.2 : EuclideanSpace ℂ (Fin 2 × Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1))
  exact this.norm

lemma im_nf (y : Fin 3 → ℝ) : nf (im y) ^ 2 = 2 * ∑ i, y i ^ 2 := by
  rw [nf_sq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [im, mat, Fin.sum_univ_three]; ring

/-- The limit of the action of one factor. -/
theorem Tan.gap {U : α → su2.carrier} {y : Fin 3 → ℝ} (h : Tan l s U y) : Tendsto (fun a => (s a ^ 2)⁻¹ * gap (U a)) l (𝓝 ((∑ i, y i ^ 2) / 2)) := by
  have a := (((nf_cont.tendsto _).comp h).pow 2).div_const 4
  rw [im_nf] at a
  have e : 2 * ∑ i, y i ^ 2 = 4 * ((∑ i, y i ^ 2) / 2) := by ring
  rw [e, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at a
  refine a.congr fun a => ?_
  show nf ((((s a)⁻¹ : ℝ) : ℂ) • ((U a : M2) - 1)) ^ 2 / 4 = _
  rw [gap_far]
  unfold far
  have q : nf ((((s a)⁻¹ : ℝ) : ℂ) • ((U a : M2) - 1)) ^ 2 = (s a ^ 2)⁻¹ * nf ((U a : M2) - 1) ^ 2 := by
    rw [nf_sq, nf_sq]
    simp only [Matrix.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]; ring
  rw [q]; ring
end Family

/-! ## The family of the ball -/

lemma squeeze_r2 (s : ℝ) (x : Fin 4 → ℝ) : r2 (squeeze s x) = x 0 ^ 2 + s ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by simp [r2, squeeze]; ring

lemma pt_gap {x : Fin 4 → ℝ} (h : r2 x ≠ 0) : gap (pt x) = 1 - x 0 / √(r2 x) := by
  unfold gap
  rw [pt_coe h, Matrix.trace_fin_two]
  simp [mat]; ring

/-- In the front half of the ball the direction is `y / x₀`. -/
theorem pt_tan {x : Fin 4 → ℝ} (h : 0 < x 0) : Tan (𝓝[>] 0) id (fun s => pt (squeeze s x)) ![x 1 / x 0, x 2 / x 0, x 3 / x 0] := by
  set q := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 with hq
  have q0 : 0 ≤ q := by positivity
  set r : ℝ → ℝ := fun s => √(x 0 ^ 2 + s ^ 2 * q) with hr
  have rc : Continuous r := by rw [hr]; fun_prop
  have r0 : r 0 = x 0 := by simp [hr, Real.sqrt_sq h.le]
  have rl : Tendsto r (𝓝[>] 0) (𝓝 (x 0)) := by rw [← r0]; exact (rc.tendsto 0).mono_left nhdsWithin_le_nhds
  have rp : ∀ s, 0 < r s := fun s => Real.sqrt_pos.2 (by positivity)
  have sl : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have l0 : Tendsto (fun s => s⁻¹ * (x 0 / r s - 1)) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto (fun s => -(s * q) / (r s * (x 0 + r s))) (𝓝[>] 0) (𝓝 (-(0 * q) / (x 0 * (x 0 + x 0)))) :=
      ((sl.mul_const q).neg).div (rl.mul (tendsto_const_nhds.add rl)) (by positivity)
    rw [zero_mul, neg_zero, zero_div] at a
    refine a.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have s0 : s ≠ 0 := (show (0 : ℝ) < s from hs).ne'
    have e : r s ^ 2 = x 0 ^ 2 + s ^ 2 * q := Real.sq_sqrt (by positivity)
    have := rp s
    have : x 0 + r s ≠ 0 := by positivity
    field_simp
    nlinarith
  have li : ∀ a : ℝ, Tendsto (fun s => s⁻¹ * (s * a / r s)) (𝓝[>] 0) (𝓝 (a / x 0)) := fun a => by
    refine ((tendsto_const_nhds (x := a)).div rl h.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have s0 : s ≠ 0 := (show (0 : ℝ) < s from hs).ne'
    show a / r s = s⁻¹ * (s * a / r s)
    rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ s0, one_mul]
  have v : Tendsto (fun s => ![s⁻¹ * (x 0 / r s - 1), s⁻¹ * (s * x 1 / r s), s⁻¹ * (s * x 2 / r s), s⁻¹ * (s * x 3 / r s)]) (𝓝[>] 0) (𝓝 ![0, x 1 / x 0, x 2 / x 0, x 3 / x 0]) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact l0
    · exact li _
    · exact li _
    · exact li _
  have w := (mat_cont.tendsto _).comp v
  unfold Tan
  have e : im ![x 1 / x 0, x 2 / x 0, x 3 / x 0] = mat ![0, x 1 / x 0, x 2 / x 0, x 3 / x 0] := by unfold im; simp
  rw [e]
  refine w.congr fun s => ?_
  have n : r2 (squeeze s x) ≠ 0 := by rw [squeeze_r2]; positivity
  have rs : √(r2 (squeeze s x)) = r s := by rw [squeeze_r2]
  show mat _ = ((s⁻¹ : ℝ) : ℂ) • ((pt (squeeze s x) : M2) - 1)
  rw [pt_coe n, rs]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, squeeze] <;> ring_nf <;> simp

/-- Inside the ball the action grows at least like the squared distance. -/
theorem pt_low {s : ℝ} {x : Fin 4 → ℝ} (h : r2 (squeeze s x) < 1) (n : r2 (squeeze s x) ≠ 0) : s ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / 2 ≤ gap (pt (squeeze s x)) := by
  rw [pt_gap n]
  have rp : 0 < r2 (squeeze s x) := lt_of_le_of_ne (r2_nonneg _) n.symm
  set r := √(r2 (squeeze s x)) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 rp
  have e : r ^ 2 = x 0 ^ 2 + s ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by rw [hr, Real.sq_sqrt rp.le, squeeze_r2]
  have r1 : r ^ 2 < 1 := by rw [hr, Real.sq_sqrt rp.le]; exact h
  have z : squeeze s x 0 = x 0 := rfl
  rw [z]
  have a : (1 - x 0 / r) * r ^ 2 = r ^ 2 - x 0 * r := by field_simp
  have a0 : x 0 ≤ r := by nlinarith [sq_nonneg (s * x 1), sq_nonneg (s * x 2), sq_nonneg (s * x 3), mul_pow s (x 1) 2, mul_pow s (x 2) 2, mul_pow s (x 3) 2]
  have g0 : 0 ≤ 1 - x 0 / r := by rw [sub_nonneg, div_le_one r0]; exact a0
  have k : 1 - x 0 / r ≥ (1 - x 0 / r) * r ^ 2 := by nlinarith
  nlinarith [sq_nonneg (r - x 0)]

/-- In the back half the action does not tend to zero. -/
theorem pt_back {x : Fin 4 → ℝ} (h : x 0 < 0) (s : ℝ) : 1 ≤ gap (pt (squeeze s x)) := by
  have n : r2 (squeeze s x) ≠ 0 := by rw [squeeze_r2]; have := sq_pos_of_neg h; positivity
  rw [pt_gap n]
  have : squeeze s x 0 / √(r2 (squeeze s x)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by show x 0 ≤ 0; exact h.le) (Real.sqrt_nonneg _)
  linarith

end YMGap.Ball
end
#print axioms YMGap.Ball.Tan.gap
#print axioms YMGap.Ball.pt_tan
#print axioms YMGap.Ball.pt_low

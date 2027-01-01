import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # A barrier for the box test number

If the derivative of `f` is at most `r f (l + c √l)` with `l = log (1/f)`, then `√l + c` falls at most like `exp (-R/2)`, where `R' = r`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open Filter
noncomputable section
namespace YMGap.Scale

/-- The right side of the inequality for the jump, as a function of the number. -/
def pace (c A : ℝ) : ℝ := A * (-Real.log A + c * √(-Real.log A))

lemma pace_exp (c : ℝ) {w : ℝ} (w0 : 0 ≤ w) : pace c (Real.exp (-w ^ 2)) = Real.exp (-w ^ 2) * (w * (w + c)) := by
  unfold pace; rw [Real.log_exp, neg_neg, Real.sqrt_sq w0]; ring

lemma level {w : ℝ} (h : 1.69 ≤ w) : Real.exp (-w ^ 2) ≤ 0.058 := by
  have a : (2.856 : ℝ) ≤ w ^ 2 := by nlinarith
  have b : Real.exp 2.856 ≥ 1 / 0.058 := by
    have e : Real.exp 2.856 = Real.exp 1 ^ 2 * Real.exp 0.856 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have e1 := Real.exp_one_gt_d9
    have e2 : (2.3531 : ℝ) ≤ Real.exp 0.856 := by
      have := Real.sum_le_exp_of_nonneg (x := 0.856) (by norm_num) 7
      refine le_trans ?_ this
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [e]
    have e3 : (7.38905 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
    have := mul_le_mul e3 e2 (by norm_num) (by positivity)
    refine le_trans ?_ this; norm_num
  calc Real.exp (-w ^ 2) ≤ Real.exp (-2.856) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 2.856)⁻¹ := Real.exp_neg _
    _ ≤ (1 / 0.058)⁻¹ := inv_anti₀ (by norm_num) b
    _ = 0.058 := by norm_num

/-- A function with a nonnegative derivative grows. -/
lemma grows {b₀ b₁ : ℝ} {R r : ℝ → ℝ} (dR : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt R (r x) x) (r0 : ∀ x, b₀ ≤ x → x ≤ b₁ → 0 ≤ r x) {x : ℝ} (hx : b₀ ≤ x) (hx' : x ≤ b₁) : R x ≤ R b₁ := by
  have h1 := hx.trans hx'
  have cR : ContinuousOn R (Set.Icc b₀ b₁) := fun y hy => (dR y hy.1 hy.2).continuousAt.continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc b₀ b₁) cR (fun y hy => ?_) (fun y hy => ?_) ⟨hx, hx'⟩ ⟨h1, le_rfl⟩ hx'
  · rw [interior_Icc] at hy; exact (dR y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hy; rw [(dR y hy.1.le hy.2.le).deriv]; exact r0 y hy.1.le hy.2.le

/-- **The barrier.** -/
theorem barrier {b₀ b₁ c u : ℝ} {R r f J : ℝ → ℝ} (h1 : b₀ ≤ b₁) (c0 : 0 ≤ c) (dR : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt R (r x) x) (r0 : ∀ x, b₀ ≤ x → x ≤ b₁ → 0 ≤ r x)
    (D : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt f (J x) x) (hu1 : (1.7 + c) * Real.exp ((R b₁ - R b₀) / 2) ≤ u) (init : f b₀ ≤ Real.exp (-u ^ 2))
    (bound : ∀ x, b₀ ≤ x → x ≤ b₁ → f x ≤ 0.058 → J x ≤ r x * pace c (f x)) : f b₁ ≤ 0.058 := by
  have mono : ∀ x, b₀ ≤ x → x ≤ b₁ → R x ≤ R b₁ := fun x hx hx' => grows dR r0 hx hx'
  set Δ := R b₁ - R b₀ with hΔ
  -- the barrier
  set ε := 0.02 / ((1.7 + c) * (b₁ - b₀ + 1)) with hε
  have l0 : 0 < b₁ - b₀ + 1 := by linarith
  have ε0 : 0 < ε := by positivity
  let w : ℝ → ℝ := fun x => (u + c) * Real.exp (-(R x - R b₀ + ε * (x - b₀)) / 2) - c
  have wb : w b₀ = u := by simp only [w, sub_self, mul_zero, add_zero, neg_zero, zero_div, Real.exp_zero, mul_one]; ring
  have low : ∀ x, b₀ ≤ x → x ≤ b₁ → 1.69 ≤ w x := fun x hx hx' => by
    have e1 : ε * (x - b₀) / 2 ≤ 0.01 / (1.7 + c) := by
      have a : ε * (b₁ - b₀ + 1) = 0.02 / (1.7 + c) := by rw [hε]; field_simp
      have b : ε * (x - b₀) ≤ ε * (b₁ - b₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) ε0.le
      have : (0.01 : ℝ) / (1.7 + c) = 0.02 / (1.7 + c) / 2 := by ring
      rw [this]; linarith
    have e2 : Real.exp (-Δ / 2) * (1 - 0.01 / (1.7 + c)) ≤ Real.exp (-(R x - R b₀ + ε * (x - b₀)) / 2) := by
      have a := Real.add_one_le_exp (-(0.01 / (1.7 + c)))
      calc _ ≤ Real.exp (-Δ / 2) * Real.exp (-(0.01 / (1.7 + c))) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-Δ / 2 + -(0.01 / (1.7 + c))) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by have := mono x hx hx'; rw [hΔ]; linarith)
    have e3 : 0 ≤ 1 - 0.01 / (1.7 + c) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have e4 : (1.7 + c) * (1 - 0.01 / (1.7 + c)) = 1.69 + c := by field_simp; ring
    have e5 : (1.7 + c) * Real.exp (Δ / 2) * (Real.exp (-Δ / 2) * (1 - 0.01 / (1.7 + c))) = 1.69 + c := by
      have : Real.exp (Δ / 2) * Real.exp (-Δ / 2) = 1 := by rw [← Real.exp_add, show Δ / 2 + -Δ / 2 = 0 by ring, Real.exp_zero]
      calc _ = (1.7 + c) * (1 - 0.01 / (1.7 + c)) * (Real.exp (Δ / 2) * Real.exp (-Δ / 2)) := by ring
        _ = _ := by rw [this, mul_one, e4]
    have e6 := mul_le_mul (hu1.trans (le_add_of_nonneg_right c0)) e2 (mul_nonneg (Real.exp_pos _).le e3) (add_nonneg ((by positivity : (0 : ℝ) ≤ (1.7 + c) * Real.exp (Δ / 2)).trans hu1) c0)
    rw [e5] at e6
    show 1.69 ≤ (u + c) * _ - c; linarith
  have dw : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt w (-((r x + ε) / 2) * (w x + c)) x := fun x hx hx' => by
    have a := ((dR x hx hx').sub_const (R b₀)).add (((hasDerivAt_id x).sub_const b₀).const_mul ε)
    have b := ((a.neg.div_const 2).exp.const_mul (u + c)).sub_const c
    refine b.congr_deriv ?_
    simp only [w, id, Pi.add_apply, Pi.neg_apply]; ring
  have dB : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt (fun x => Real.exp (-w x ^ 2)) ((r x + ε) * (Real.exp (-w x ^ 2) * (w x * (w x + c)))) x := fun x hx hx' => by
    have b := ((dw x hx hx').pow 2).neg.exp
    refine b.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply]; push_cast; ring
  have fin := image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := J) (a := b₀) (b := b₁)
    (fun x hx => (D x hx.1 hx.2).continuousAt.continuousWithinAt) (fun x hx => (D x hx.1 hx.2.le).hasDerivWithinAt)
    (B := fun x => Real.exp (-w x ^ 2)) (B' := fun x => (r x + ε) * (Real.exp (-w x ^ 2) * (w x * (w x + c)))) (by show f b₀ ≤ Real.exp (-w b₀ ^ 2); rw [wb]; exact init)
    (fun x hx => (dB x hx.1 hx.2).continuousAt.continuousWithinAt) (fun x hx => (dB x hx.1 hx.2.le).hasDerivWithinAt)
    (fun x hx e => by
      have e' : f x = Real.exp (-w x ^ 2) := e
      have l := low x hx.1 hx.2.le
      have w0 : 0 < w x := by linarith
      have b := bound x hx.1 hx.2.le (e'.le.trans (level l))
      rw [e', pace_exp c w0.le] at b
      have p : 0 < Real.exp (-w x ^ 2) * (w x * (w x + c)) := by positivity
      show J x < _; nlinarith)
  exact (fin (Set.right_mem_Icc.2 h1)).trans (level (low b₁ h1 le_rfl))

end YMGap.Scale
end
#print axioms YMGap.Scale.barrier

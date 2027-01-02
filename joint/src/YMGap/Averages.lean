import Mathlib

/-! # Only averages of the change of the action matter

Let two positive weights `exp f` and `exp g` be given on one space, and two more, `exp F` and `exp H`, on another. The change of `2 log ∫ exp f - log ∫ exp F` is at most a difference of two means: the mean of `g - f` under the new weight, and the mean of `H - F` under the old one. No bound on `g - f` at each point is used. So rare configurations where the change is large do no harm. -/

set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace YMGap.Averages

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The mean of `h` under the weight `exp f`. -/
def mean (μ : Measure X) (f h : X → ℝ) : ℝ := (∫ x, h x * Real.exp (f x) ∂μ) / ∫ x, Real.exp (f x) ∂μ

/-- **The Gibbs inequality.** -/
theorem gibbs {μ : Measure X} (μ0 : μ ≠ 0) {f g : X → ℝ} (hf : Integrable (fun x => Real.exp (f x)) μ) (hg : Integrable (fun x => Real.exp (g x)) μ) (hd : Integrable (fun x => (g x - f x) * Real.exp (f x)) μ) :
    Real.log (∫ x, Real.exp (f x) ∂μ) + mean μ f (fun x => g x - f x) ≤ Real.log (∫ x, Real.exp (g x) ∂μ) := by
  have : NeZero μ := ⟨μ0⟩
  have Z0 : 0 < ∫ x, Real.exp (f x) ∂μ := integral_exp_pos hf
  set Z := ∫ x, Real.exp (f x) ∂μ with hZ
  set D := ∫ x, (g x - f x) * Real.exp (f x) ∂μ with hD
  set m := D / Z with hm
  have mZ : m * Z = D := div_mul_cancel₀ _ Z0.ne'
  have pt : ∀ x, Real.exp m * ((1 - m) * Real.exp (f x) + (g x - f x) * Real.exp (f x)) ≤ Real.exp (g x) := fun x => by
    have e : Real.exp (g x) = Real.exp m * Real.exp (f x) * Real.exp (g x - f x - m) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have q := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g x - f x - m)) (mul_pos (Real.exp_pos m) (Real.exp_pos (f x))).le
    rw [e]; refine le_trans (le_of_eq ?_) q; ring
  have I := integral_mono (((hf.const_mul (1 - m)).add hd).const_mul (Real.exp m)) hg pt
  have e : ∫ x, Real.exp m * ((1 - m) * Real.exp (f x) + (g x - f x) * Real.exp (f x)) ∂μ = Real.exp m * Z := by
    rw [integral_const_mul, integral_add (hf.const_mul _) hd, integral_const_mul, ← hZ, ← hD]
    congr 1; linarith only [mZ]
  have I' : Real.exp m * Z ≤ ∫ x, Real.exp (g x) ∂μ := e ▸ I
  have l := Real.log_le_log (mul_pos (Real.exp_pos _) Z0) I'
  rw [Real.log_mul (Real.exp_pos _).ne' Z0.ne', Real.log_exp] at l
  show Real.log Z + m ≤ _
  linarith only [l]

/-- `Z` and `Z'` are the integrals of two positive weights on one space. -/
structure Weights (μ : Measure X) (f g : X → ℝ) (Z Z' : ℝ) : Prop where
  ne : μ ≠ 0
  old : Integrable (fun x => Real.exp (f x)) μ
  new : Integrable (fun x => Real.exp (g x)) μ
  left : Integrable (fun x => (g x - f x) * Real.exp (f x)) μ
  right : Integrable (fun x => (f x - g x) * Real.exp (g x)) μ
  eq : Z = ∫ x, Real.exp (f x) ∂μ
  eq' : Z' = ∫ x, Real.exp (g x) ∂μ

/-- **The Averages Theorem.** The half box has `v` cells and the full box has `2 v`. If the mean change of the action per cell is at most `c + η` in the half box, under the new weight, and at least `c - η` in the full box, under the old weight, the number grows by at most `4 η v`. The constant `c` has no effect. -/
theorem averages {μ : Measure X} {ν : Measure Y} {f g : X → ℝ} {F H : Y → ℝ} {Zh Zh' Zf Zf' c η v : ℝ} (h : Weights μ f g Zh Zh') (k : Weights ν F H Zf Zf')
    (half : mean μ g (fun x => g x - f x) ≤ (c + η) * v) (full : (c - η) * (2 * v) ≤ mean ν F (fun y => H y - F y)) :
    2 * Real.log Zh' - Real.log Zf' ≤ 2 * Real.log Zh - Real.log Zf + 4 * η * v := by
  have a := gibbs h.ne h.new h.old h.right
  have b := gibbs k.ne k.old k.new k.left
  have e : mean μ g (fun x => f x - g x) = -mean μ g (fun x => g x - f x) := by
    unfold mean
    rw [← neg_div, ← integral_neg]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [← h.eq, ← h.eq', e] at a
  rw [← k.eq, ← k.eq'] at b
  linarith only [a, b, half, full]

end YMGap.Averages
end
#print axioms YMGap.Averages.gibbs
#print axioms YMGap.Averages.averages

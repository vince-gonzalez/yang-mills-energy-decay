import YMGap.Drop
import YMGap.Pace

/-! # One climb at the true rate

Let `A` be the box test number and `l = log (1/A)`. If its derivative in `β` is at most `r(β) A (l + c √l)`, the size at which the box test holds grows at most like `exp ∫ r`. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.FullWidth YMGap.Climb Syl
noncomputable section
namespace YMGap.Scale

variable {d : ℕ} {G : UGroup d}

/-- **The True-Scale Theorem.** Let the box test hold at `b₀` and `L₀`. If between `b₀` and `b₁` the jump at the size `s` is at most `R'(β) A (l + c √l)`, `l = log (1/A)`, as long as the box test holds there, and `s ≥ 100 L₀ ((1.7 + c)² exp (R b₁ - R b₀) + 1)`, then the box test holds at `b₁` and `s`. -/
theorem true_scale {b₀ b₁ c : ℝ} {R r : ℝ → ℝ} (h0 : 0 ≤ b₀) (h1 : b₀ ≤ b₁) (c0 : 0 ≤ c) (dR : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt R (r x) x) (r0 : ∀ x, b₀ ≤ x → x ≤ b₁ → 0 ≤ r x)
    {L₀ s : ℕ} (hL : 256 ≤ L₀) (pass : num G b₀ L₀ ≤ 0.058) [NeZero s] (hs : 100 * L₀ * ((1.7 + c) ^ 2 * Real.exp (R b₁ - R b₀) + 1) ≤ s)
    (bound : ∀ x, b₀ ≤ x → x ≤ b₁ → num G x s ≤ 0.058 → jump G x s ≤ r x * pace c (num G x s)) : num G b₁ s ≤ 0.058 := by
  have L0 : (0 : ℝ) < L₀ := by exact_mod_cast (show 0 < L₀ by omega)
  set Δ := R b₁ - R b₀ with hΔ
  have sL : L₀ ≤ s := by
    have : (L₀ : ℝ) ≤ s := by
      refine le_trans ?_ hs
      have : 0 ≤ (1.7 + c) ^ 2 * Real.exp Δ := by positivity
      nlinarith
    exact_mod_cast this
  set u := √((s : ℝ) / (100 * L₀) - 1) with hu
  have q : (1.7 + c) ^ 2 * Real.exp Δ ≤ (s : ℝ) / (100 * L₀) - 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 100 * L₀)).2 ((mul_comm _ _).trans_le hs)
    linarith
  have hu2 : u ^ 2 = (s : ℝ) / (100 * L₀) - 1 := Real.sq_sqrt (le_trans (by positivity) q)
  have hu1 : (1.7 + c) * Real.exp (Δ / 2) ≤ u := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) q)
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have init : num G b₀ s ≤ Real.exp (-u ^ 2) := by
    have h := purity_abstract (SylWilson.symSpec G h0) hL pass s sL
    refine (show num G b₀ s ≤ _ from h).trans ?_
    have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc _ ≤ Real.exp 1 * Real.exp (-((s : ℝ) / (100 * L₀))) := mul_le_mul_of_nonneg_right two (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, hu2]; congr 1; ring
  have D : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt (fun b => num G b s) (jump G x s) x := fun x hx _ => num_deriv (h0.trans hx) (by omega)
  exact barrier (f := fun b => num G b s) (J := fun x => jump G x s) h1 c0 dR r0 D hu1 init bound

/-- **Bounded physical size.** With the spacing `exp (-R β)` the box test holds at a bounded physical size for all `β ≥ b₀`. -/
theorem bounded_size {b₀ c : ℝ} {R r : ℝ → ℝ} (h0 : 0 ≤ b₀) (c0 : 0 ≤ c) (dR : ∀ x, b₀ ≤ x → HasDerivAt R (r x) x) (r0 : ∀ x, b₀ ≤ x → 0 ≤ r x) {L₀ : ℕ} (hL : 256 ≤ L₀) (pass : num G b₀ L₀ ≤ 0.058)
    (bound : ∀ x, b₀ ≤ x → ∀ s : ℕ, ∀ _ : NeZero s, 256 ≤ s → num G x s ≤ 0.058 → jump G x s ≤ r x * pace c (num G x s)) :
    ∃ K : ℝ, 0 < K ∧ ∀ β, b₀ ≤ β → ∃ s : ℕ, 256 ≤ s ∧ Real.exp (-R β) * s ≤ K ∧ num G β s ≤ 0.058 := by
  have L0 : (0 : ℝ) < L₀ := by exact_mod_cast (show 0 < L₀ by omega)
  have L1 : (1 : ℝ) ≤ L₀ := by exact_mod_cast (show 1 ≤ L₀ by omega)
  refine ⟨100 * L₀ * ((1.7 + c) ^ 2 * Real.exp (-R b₀)) + (100 * L₀ + 1) * Real.exp (-R b₀), by positivity, fun β hβ => ?_⟩
  set t := 100 * (L₀ : ℝ) * ((1.7 + c) ^ 2 * Real.exp (R β - R b₀) + 1) with ht
  have t0 : 100 * (L₀ : ℝ) ≤ t := by
    have : 0 ≤ (1.7 + c) ^ 2 * Real.exp (R β - R b₀) := by positivity
    rw [ht]; nlinarith
  have big : 256 ≤ ⌈t⌉₊ := by
    have : (L₀ : ℝ) ≤ ⌈t⌉₊ := by linarith [Nat.le_ceil t]
    exact hL.trans (by exact_mod_cast this)
  haveI : NeZero ⌈t⌉₊ := ⟨by omega⟩
  refine ⟨⌈t⌉₊, big, ?_, true_scale h0 hβ c0 (fun x h _ => dR x h) (fun x h _ => r0 x h) hL pass (Nat.le_ceil t) fun x h _ h3 => bound x h _ _ big h3⟩
  have up : (⌈t⌉₊ : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have m : R b₀ ≤ R β := grows (b₀ := b₀) (fun x h _ => dR x h) (fun x h _ => r0 x h) le_rfl hβ
  have e1 : Real.exp (-R β) * Real.exp (R β - R b₀) = Real.exp (-R b₀) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-R β) ≤ Real.exp (-R b₀) := Real.exp_le_exp.2 (by linarith)
  calc Real.exp (-R β) * ⌈t⌉₊ ≤ Real.exp (-R β) * (t + 1) := mul_le_mul_of_nonneg_left up (Real.exp_pos _).le
    _ = 100 * L₀ * ((1.7 + c) ^ 2 * (Real.exp (-R β) * Real.exp (R β - R b₀))) + (100 * L₀ + 1) * Real.exp (-R β) := by rw [ht]; ring
    _ ≤ _ := by rw [e1]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e2 (by positivity))

end YMGap.Scale
end
#print axioms YMGap.Scale.true_scale
#print axioms YMGap.Scale.bounded_size

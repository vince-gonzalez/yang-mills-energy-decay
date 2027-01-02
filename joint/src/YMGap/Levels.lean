import YMGap.Steady
import YMGap.Half

/-! # The levels of the box

The number of a box depends on the ratios of the eigenvalues of its transfer matrix to the largest one. Write such a ratio as `exp (-E)`, where `E` is the energy above the vacuum. Suppose the energies at `b₁` can be matched one to one with those at `b₀`, such that none is less than `δ` times its partner. Then the
box at `b₁` with length `n` has at most twice the number of the box at `b₀` with length `δ n`. No derivative in `β` is used. The hypothesis is open. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.FullWidth Syl
noncomputable section
namespace YMGap.Erosion

/-- **Matched levels.** The ratios `y` for `f₁` and `x` for `f₀` have `y i ≤ x i ^ δ`. With `x = exp (-E)` this says `E₁ i ≥ δ E₀ i`. -/
def Matched (f₀ f₁ : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∃ (ι : Type) (x y : ι → ℝ) (j : ι) (p q : ℝ), 0 < p ∧ 0 < q ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ x i ^ δ) ∧ y j = 1 ∧
    (∀ t, 2 ≤ t → HasSum (fun i => x i ^ t) (f₀ t / p ^ t)) ∧ ∀ t, 2 ≤ t → HasSum (fun i => y i ^ t) (f₁ t / q ^ t)

theorem matched {f₀ f₁ : ℕ → ℝ} (h₀ : Spec f₀) (h₁ : Spec f₁) {δ : ℝ} (d0 : 0 ≤ δ) (h : Matched f₀ f₁ δ) {s n : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n) (hsn : (s : ℝ) ≤ δ * n) :
    Af f₁ n ≤ 2 * Af f₀ s := by
  obtain ⟨ι, x, y, j, p, q, p0, q0, x0, x1, y0, yx, yj, hx, hy⟩ := h
  have le : f₁ n / q ^ n ≤ f₀ s / p ^ s := by
    refine hasSum_le (fun i => ?_) (hy n hn) (hx s hs)
    calc y i ^ n ≤ (x i ^ δ) ^ n := pow_le_pow_left₀ (y0 i) (yx i) n
      _ = x i ^ (δ * n) := by rw [Real.rpow_mul (x0 i), Real.rpow_natCast]
      _ ≤ x i ^ (s : ℝ) := Real.rpow_le_rpow_of_exponent_ge' (x0 i) (x1 i) (Nat.cast_nonneg _) hsn
      _ = x i ^ s := Real.rpow_natCast _ _
  have one : 1 ≤ f₁ (2 * n) / q ^ (2 * n) := by
    have := le_hasSum (hy (2 * n) (by omega)) j fun i _ => pow_nonneg (y0 i) _
    rwa [yj, one_pow] at this
  have l1 := le.trans (Half.le_exp h₀ p0 x0 x1 hx hs)
  have pos : 0 < f₁ n / q ^ n := div_pos (h₁.pos hn) (by positivity)
  have l2 := Real.log_le_log pos l1
  rw [Real.log_exp] at l2
  rw [Half.number_eq h₁ q0 hn]
  linarith only [l2, Real.log_nonneg one]

variable {d : ℕ} {G : UGroup d}

/-- **The Level Theorem.** If the box test holds at `b₀` and `L₀`, and the energies of the box with three sides `2 m L₀ k` at `b₁` are matched with those at `b₀` up to the factor `δ ≥ 2/m`, the test holds at `b₁` at the size `m L₀ k`, when `k` is of the order of `log m`. -/
theorem levels {b₀ b₁ δ : ℝ} (h0 : 0 ≤ b₀) (h1 : 0 ≤ b₁) {L₀ : ℕ} (hL : 256 ≤ L₀) (pass : Climb.num G b₀ L₀ ≤ 0.058) {m k : ℕ} (m2 : 2 ≤ m) (hk : 1 ≤ k) (d0 : 0 ≤ δ) (hm : 2 ≤ δ * m)
    (h : Matched (fun t => SylWilson.Zw G b₀ t (2 * (m * (L₀ * k))) (2 * (m * (L₀ * k))) (2 * (m * (L₀ * k)))) (fun t => SylWilson.Zw G b₁ t (2 * (m * (L₀ * k))) (2 * (m * (L₀ * k))) (2 * (m * (L₀ * k)))) δ)
    (hs : 32 * (m : ℝ) ^ 3 * Real.exp (-((k : ℝ) / 50)) ≤ 0.058) : Climb.num G b₁ (m * (L₀ * k)) ≤ 0.058 := by
  have lk : L₀ ≤ L₀ * k := Nat.le_mul_of_pos_right _ hk
  have big : L₀ * k ≤ m * (L₀ * k) := Nat.le_mul_of_pos_left _ (by omega)
  have V2 : 2 ≤ 2 * (m * (L₀ * k)) := by omega
  have a := matched ((SylWilson.symSpec G h0).spec _ _ _ V2 V2 V2) ((SylWilson.symSpec G h1).spec _ _ _ V2 V2 V2) d0 h (s := 2 * (L₀ * k)) (n := m * (L₀ * k)) (by omega) (by omega)
    (by push_cast
        have p : 0 ≤ (L₀ : ℝ) * k := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right hm p])
  have l := begins h0 hL pass (m := m) (k := k) (t := 2 * (L₀ * k)) m2 hk le_rfl
  have a' : Climb.num G b₁ (m * (L₀ * k)) ≤ 2 * cell G (2 * (m * (L₀ * k))) (2 * (L₀ * k)) b₀ := a
  linarith only [a', l, hs]

end YMGap.Erosion
end
#print axioms YMGap.Erosion.matched
#print axioms YMGap.Erosion.levels

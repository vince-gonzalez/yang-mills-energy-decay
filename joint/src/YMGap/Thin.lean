import YMGap.Pace

/-! # Thinning

A family `u t`, indexed by a length `t`, whose derivative in `β` is at most `r t (u (t-1) - u t)`. While `β` grows, each unit of the length is lost at the rate `r`. So at the end the value at `L` is at most a mean of the values at the start over the lengths that are left. Here is the bound that is needed: the value at the start
beyond the length `τ`, plus a small term for the chance that less than `τ` is left. -/

set_option autoImplicit false
open Filter
noncomputable section
namespace YMGap.Thin

theorem thin {u J : ℕ → ℝ → ℝ} {R r : ℝ → ℝ} {b₀ b₁ a U : ℝ} {τ L : ℕ} (hb : b₀ ≤ b₁) (hL : τ ≤ L) (a0 : 0 ≤ a) (U0 : 0 ≤ U)
    (dR : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt R (r x) x) (r0 : ∀ x, b₀ ≤ x → x ≤ b₁ → 0 ≤ r x)
    (D : ∀ t, τ ≤ t → t < L → ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt (u (t + 1)) (J (t + 1) x) x)
    (bound : ∀ t, τ ≤ t → t < L → ∀ x, b₀ ≤ x → x ≤ b₁ → J (t + 1) x ≤ r x * ((t + 1 : ℕ) * (u t x - u (t + 1) x)))
    (start : ∀ t, τ ≤ t → t < L → u (t + 1) b₀ ≤ a) (edge : ∀ x, b₀ ≤ x → x ≤ b₁ → u τ x ≤ U) :
    u L b₁ ≤ a + U * 2 ^ τ * (1 - Real.exp (-(R b₁ - R b₀)) / 2) ^ L := by
  set E : ℝ → ℝ := fun x => Real.exp (-(R x - R b₀)) with hE
  set w : ℕ → ℝ → ℝ := fun t x => a + U * 2 ^ τ * (1 - E x / 2) ^ t with hw
  have E0 : ∀ x, 0 < E x := fun x => Real.exp_pos _
  have E1 : ∀ x, b₀ ≤ x → x ≤ b₁ → E x ≤ 1 := fun x hx hx' => by
    have := Scale.grows (b₀ := b₀) (b₁ := x) (fun y h h' => dR y h (h'.trans hx')) (fun y h h' => r0 y h (h'.trans hx')) le_rfl hx
    exact Real.exp_le_one_iff.2 (by linarith)
  have C0 : 0 ≤ U * 2 ^ τ := by positivity
  have all : ∀ t, τ ≤ t → t ≤ L → ∀ x, b₀ ≤ x → x ≤ b₁ → u t x ≤ w t x := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _ x hx hx'
      refine (edge x hx hx').trans ?_
      have h : (1 : ℝ) / 2 ≤ 1 - E x / 2 := by linarith [E1 x hx hx']
      have k : (1 : ℝ) ≤ 2 ^ τ * (1 - E x / 2) ^ τ := by
        rw [← mul_pow]; exact one_le_pow₀ (by linarith)
      have := mul_le_mul_of_nonneg_left k U0
      simp only [hw]; linarith only [this, a0]
    | succ t ht ih =>
      intro hl x hx hx'
      have ih' := ih (by omega)
      have dE : ∀ y, b₀ ≤ y → y ≤ b₁ → HasDerivAt E (E y * -(r y)) y := fun y h h' => ((dR y h h').sub_const _).fun_neg.exp
      have dw : ∀ y, b₀ ≤ y → y ≤ b₁ → HasDerivAt (w (t + 1)) (r y * ((t + 1 : ℕ) * (w t y - w (t + 1) y))) y := fun y h h' => by
        have k := (((((dE y h h').div_const 2).const_sub 1).fun_pow (t + 1)).const_mul (U * 2 ^ τ)).const_add a
        refine k.congr_deriv ?_
        simp only [hw, Nat.add_sub_cancel, pow_succ]; ring
      have g := Scale.grows (b₀ := b₀) (b₁ := x) (R := fun y => -(Real.exp ((t + 1 : ℕ) * R y) * (u (t + 1) y - w (t + 1) y)))
        (r := fun y => -(Real.exp ((t + 1 : ℕ) * R y) * ((t + 1 : ℕ) * r y) * (u (t + 1) y - w (t + 1) y) + Real.exp ((t + 1 : ℕ) * R y) * (J (t + 1) y - r y * ((t + 1 : ℕ) * (w t y - w (t + 1) y)))))
        (fun y h h' => ((((dR y h (h'.trans hx')).const_mul _).exp).fun_mul ((D t ht (by omega) y h (h'.trans hx')).fun_sub (dw y h (h'.trans hx')))).fun_neg)
        (fun y h h' => by
          have b := bound t ht (by omega) y h (h'.trans hx')
          have i := ih' y h (h'.trans hx')
          have q : 0 ≤ r y * (t + 1 : ℕ) := mul_nonneg (r0 y h (h'.trans hx')) (Nat.cast_nonneg _)
          have i2 := mul_le_mul_of_nonneg_left i q
          have e : ((t + 1 : ℕ) * r y) * (u (t + 1) y - w (t + 1) y) + (J (t + 1) y - r y * ((t + 1 : ℕ) * (w t y - w (t + 1) y))) ≤ 0 := by linarith only [b, i2]
          have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ((t + 1 : ℕ) * R y)).le e
          linarith only [this]) le_rfl hx
      have s : u (t + 1) b₀ - w (t + 1) b₀ ≤ 0 := by
        have h1 := start t ht (by omega)
        have h2 : 0 ≤ U * 2 ^ τ * (1 - E b₀ / 2) ^ (t + 1) := mul_nonneg C0 (pow_nonneg (by linarith [E1 b₀ le_rfl hb]) _)
        simp only [hw]; linarith only [h1, h2]
      have s' := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ((t + 1 : ℕ) * R b₀)).le s
      have fin : Real.exp ((t + 1 : ℕ) * R x) * (u (t + 1) x - w (t + 1) x) ≤ 0 := by linarith only [g, s']
      have := (mul_nonpos_iff_pos_imp_nonpos.1 fin).1 (Real.exp_pos _)
      linarith only [this]
  exact all L hL le_rfl b₁ hb le_rfl

/-- A continuous function that is at most `ε / 2` as long as it is at most `ε` stays at most `ε / 2`. -/
lemma steady {f : ℝ → ℝ} {b₀ b₁ ε : ℝ} (e0 : 0 < ε) (hb : b₀ ≤ b₁) (c : ∀ x, b₀ ≤ x → x ≤ b₁ → ContinuousAt f x) (init : f b₀ ≤ ε)
    (h : ∀ x, b₀ ≤ x → x ≤ b₁ → (∀ y, b₀ ≤ y → y ≤ x → f y ≤ ε) → f x ≤ ε / 2) : f b₁ ≤ ε / 2 := by
  have cl : IsClosed ({x | f x ≤ ε} ∩ Set.Icc b₀ b₁) := by
    have co : ContinuousOn f (Set.Icc b₀ b₁) := fun x hx => (c x hx.1 hx.2).continuousWithinAt
    have := co.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := ε))
    rwa [Set.inter_comm] at this
  have all : Set.Icc b₀ b₁ ⊆ {x | f x ≤ ε} := by
    refine cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset init fun x hx hs => ?_
    have l := h x hx.1 hx.2.le fun y h1 h2 => hs ⟨h1, h2⟩
    have n : ∀ᶠ y in nhds x, f y < ε := (c x hx.1 hx.2.le).eventually_lt_const (by linarith)
    exact nhdsWithin_le_nhds (n.mono fun y hy => hy.le)
  exact h b₁ hb le_rfl fun y h1 h2 => all ⟨h1, h2⟩

end YMGap.Thin
end
#print axioms YMGap.Thin.thin
#print axioms YMGap.Thin.steady

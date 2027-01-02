import YMGap.Erosion

/-! # Erosion in boxes with a tiny number

The length inequality is needed only where the number is at most `ε`. By continuity the number never leaves this region on the way. -/

set_option autoImplicit false
open Filter YangMillsMassGap.G5A YMGap.FullWidth Syl
noncomputable section
namespace YMGap.Erosion

/-- The start, as an inequality between numbers. -/
lemma first {a b m3 e ε : ℝ} (b0 : 0 ≤ b) (m0 : 0 ≤ m3) (p0 : 0 ≤ e) (e0 : 0 < ε) (l : a ≤ 8 * m3 * (2 * e)) (hs : (16 + 9216 * b) * m3 * e ≤ ε / 2) : a ≤ ε := by
  have p : 0 ≤ b * (m3 * e) := by positivity
  linarith only [l, p, hs, e0]

lemma less {x b m3 e h : ℝ} (hx : x ≤ b) (m0 : 0 ≤ m3) (p0 : 0 ≤ e) (hs : (16 + 9216 * b) * m3 * e ≤ h) : (16 + 9216 * x) * m3 * e ≤ h := by
  have p := mul_le_mul_of_nonneg_right hx (mul_nonneg m0 p0)
  linarith only [p, hs]

variable {d : ℕ} {G : UGroup d}

/-- The number of the box at the start. -/
lemma begins {b₀ : ℝ} (h0 : 0 ≤ b₀) {L₀ : ℕ} (hL : 256 ≤ L₀) (pass : Climb.num G b₀ L₀ ≤ 0.058) {m k : ℕ} (m2 : 2 ≤ m) (hk : 1 ≤ k) {t : ℕ} (ht : 2 * (L₀ * k) ≤ t) :
    cell G (2 * (m * (L₀ * k))) t b₀ ≤ 8 * (m : ℝ) ^ 3 * (2 * Real.exp (-((k : ℝ) / 50))) := by
  have lk : L₀ ≤ L₀ * k := Nat.le_mul_of_pos_right _ hk
  have l := Tile.long (SylWilson.symSpec G h0) hL pass (T := 2 * (L₀ * k)) (m := m) (t := t) (Nat.mul_le_mul_left 2 lk) (one_le_two.trans m2) ht
  have l0 : (0 : ℝ) < L₀ := Nat.cast_pos.2 (by omega)
  have e1 : ((2 * (L₀ * k) : ℕ) : ℝ) / (100 * L₀) = k / 50 := by push_cast; field_simp; norm_num
  have e2 : m * (2 * (L₀ * k)) = 2 * (m * (L₀ * k)) := by ring
  rw [e1, e2] at l
  exact l

/-- **The Erosion Theorem.** If the box test holds at `b₀` and the size `L₀`, and the length inequality holds on `[b₀, b₁]` with the rate `r = R'` in the boxes whose number is at most `ε`, then the number at `b₁` and the size `m L₀ k` is at most `ε / 2`, for every `m ≥ 8 exp (R b₁ - R b₀)` and every `k` of the order of `log (m / ε)`. -/
theorem erosion {b₀ b₁ ε : ℝ} {R r : ℝ → ℝ} (e0 : 0 < ε) (h0 : 0 ≤ b₀) (hb : b₀ ≤ b₁) (dR : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt R (r x) x) (r0 : ∀ x, b₀ ≤ x → x ≤ b₁ → 0 ≤ r x)
    {L₀ : ℕ} (hL : 256 ≤ L₀) (pass : Climb.num G b₀ L₀ ≤ 0.058) (bound : LengthBound G b₀ b₁ ε r) {m k : ℕ} (hk : 1 ≤ k) (hm : 8 * Real.exp (R b₁ - R b₀) ≤ m)
    (hs : (16 + 9216 * b₁) * (m : ℝ) ^ 3 * Real.exp (-((k : ℝ) / 50)) ≤ ε / 2) : Climb.num G b₁ (m * (L₀ * k)) ≤ ε / 2 := by
  have m8 : (8 : ℝ) ≤ m := by
    have := Real.one_le_exp (sub_nonneg.2 (Scale.grows dR r0 le_rfl hb)); linarith only [this, hm]
  have m2 : 2 ≤ m := by have : 8 ≤ m := by exact_mod_cast m8
                        omega
  have lk : L₀ ≤ L₀ * k := Nat.le_mul_of_pos_right _ hk
  have big : 2 * (L₀ * k) ≤ m * (L₀ * k) := Nat.mul_le_mul_right _ m2
  have M0 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have P0 := (Real.exp_pos (-((k : ℝ) / 50))).le
  have c : ∀ x, b₀ ≤ x → x ≤ b₁ → ContinuousAt (cell G (2 * (m * (L₀ * k))) (m * (L₀ * k))) x := fun x hx _ => (cell_diff (h0.trans hx) (by omega) (by omega)).continuousAt
  have i : cell G (2 * (m * (L₀ * k))) (m * (L₀ * k)) b₀ ≤ ε := first (h0.trans hb) M0 P0 e0 (begins h0 hL pass m2 hk big) hs
  have n : ∀ x, b₀ ≤ x → x ≤ b₁ → (∀ y, b₀ ≤ y → y ≤ x → cell G (2 * (m * (L₀ * k))) (m * (L₀ * k)) y ≤ ε) → cell G (2 * (m * (L₀ * k))) (m * (L₀ * k)) x ≤ ε / 2 := fun x hx hx' so =>
    early h0 hx (fun y h1 h2 => dR y h1 (h2.trans hx')) (fun y h1 h2 => r0 y h1 (h2.trans hx')) hL pass (fun y h1 h2 => bound y h1 (h2.trans hx')) so hk
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub_right (Scale.grows dR r0 hx hx') _)) (by norm_num)).trans hm) (less hx' M0 P0 hs)
  have z := Thin.steady (f := cell G (2 * (m * (L₀ * k))) (m * (L₀ * k))) (b₀ := b₀) (b₁ := b₁) e0 hb c i n
  exact z

end YMGap.Erosion
end
#print axioms YMGap.Erosion.erosion

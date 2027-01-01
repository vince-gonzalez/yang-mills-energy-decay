import YMGap.FullWidth

/-! # Long and wide boxes

The number `A(t; b, c, d) = 2 log Z(t, b, c, d) - log Z(2 t, b, c, d)` does not increase with the length `t`. And a box whose other sides are `m T` costs at most `64 m ^ 3` times as much as one with sides `T` or `2 T`. -/

set_option autoImplicit false
open Syl YMGap.FullWidth
noncomputable section
namespace YMGap.Tile

lemma log_convex {f : ℕ → ℝ} (h : Spec f) {t : ℕ} (ht : 2 ≤ t) : 2 * Real.log (f (t + 1)) ≤ Real.log (f t) + Real.log (f (t + 2)) := by
  have p := h.pos ht
  have p1 := h.pos (show 2 ≤ t + 1 by omega)
  have p2 := h.pos (show 2 ≤ t + 2 by omega)
  obtain ⟨ι, μ, j, μ0, -, -, hs⟩ := h
  set c := f (t + 1) / f t with hc
  have s := ((hs (t + 2) (by omega)).sub ((hs (t + 1) (by omega)).mul_left (2 * c))).add ((hs t ht).mul_left (c ^ 2))
  have n : 0 ≤ f (t + 2) - 2 * c * f (t + 1) + c ^ 2 * f t := by
    refine s.nonneg fun i => ?_
    have : μ i ^ (t + 2) - 2 * c * μ i ^ (t + 1) + c ^ 2 * μ i ^ t = μ i ^ t * (μ i - c) ^ 2 := by ring
    rw [this]; exact mul_nonneg (pow_nonneg (μ0 i) _) (sq_nonneg _)
  have e : c * f t = f (t + 1) := div_mul_cancel₀ _ p.ne'
  have q : f (t + 1) ^ 2 ≤ f t * f (t + 2) := by
    have := mul_nonneg p.le n
    have e2 : f t * (f (t + 2) - 2 * c * f (t + 1) + c ^ 2 * f t) = f t * f (t + 2) - 2 * (c * f t) * f (t + 1) + (c * f t) ^ 2 := by ring
    rw [e2, e] at this; nlinarith only [this]
  have l := Real.log_le_log (by positivity) q
  rw [Real.log_pow, Real.log_mul p.ne' p2.ne'] at l
  exact_mod_cast l

lemma steps {f : ℕ → ℝ} (h : Spec f) {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) :
    Real.log (f (s + 1)) - Real.log (f s) ≤ Real.log (f (t + 1)) - Real.log (f t) := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih => have := log_convex h (show 2 ≤ t by omega); show _ ≤ Real.log (f (t + 2)) - _; linarith only [this, ih]

lemma antitone {f : ℕ → ℝ} (h : Spec f) {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) : Af f t ≤ Af f s := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    refine le_trans ?_ ih
    have a := steps h (show 2 ≤ t by omega) (show t ≤ 2 * t by omega)
    have b := steps h (show 2 ≤ t by omega) (show t ≤ 2 * t + 1 by omega)
    unfold Af
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    linarith only [a, b]

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- One side made `m` times longer. -/
lemma widen (hZ : SymSpec Z) {T m c d : ℕ} (hT : 2 ≤ T) (hm : 1 ≤ m) (hc : 2 ≤ c) (hd : 2 ≤ d) : A4 Z T (m * T) c d ≤ m * (A4 Z T T c d + A4 Z T (2 * T) c d) := by
  have f1 := cap_log (hZ.spec T c d hT hc hd) hT hm
  have f2 := grow_log (hZ.spec (2 * T) c d (by omega) hc hd) hT hm
  rw [hZ.s01 (m * T) T c d] at f1
  rw [hZ.s01 (2 * T) (2 * T) c d, hZ.s01 T (2 * T) c d, hZ.s01 (m * T) (2 * T) c d] at f2
  unfold A4 Af
  simp only
  rw [hZ.s01 T (2 * T) c d]
  linarith only [f1, f2]

/-- All three sides made `m` times longer. -/
theorem tile (hZ : SymSpec Z) {T m : ℕ} (hT : 2 ≤ T) (hm : 1 ≤ m) {x : ℝ} (h : ∀ b c d, (b = T ∨ b = 2 * T) → (c = T ∨ c = 2 * T) → (d = T ∨ d = 2 * T) → A4 Z T b c d ≤ x) :
    A4 Z T (m * T) (m * T) (m * T) ≤ 8 * (m : ℝ) ^ 3 * x := by
  have M : 2 ≤ m * T := hT.trans (Nat.le_mul_of_pos_left _ hm)
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have two : ∀ b, (b = T ∨ b = 2 * T) → 2 ≤ b := fun b hb => by omega
  have rot : ∀ b c d, A4 Z T b c d = A4 Z T d b c := A4_rot3 hZ T
  have h1 : ∀ c d, (c = T ∨ c = 2 * T) → (d = T ∨ d = 2 * T) → A4 Z T (m * T) c d ≤ m * (2 * x) := fun c d hc hd =>
    (widen hZ hT hm (two c hc) (two d hd)).trans (mul_le_mul_of_nonneg_left (by linarith [h T c d (.inl rfl) hc hd, h (2 * T) c d (.inr rfl) hc hd]) m0)
  have h2 : ∀ d, (d = T ∨ d = 2 * T) → A4 Z T (m * T) (m * T) d ≤ m * (2 * (m * (2 * x))) := fun d hd => by
    have k : ∀ b, (b = T ∨ b = 2 * T) → A4 Z T b (m * T) d ≤ m * (2 * x) := fun b hb => by rw [A4_swap12 hZ]; exact h1 b d hb hd
    exact (widen hZ hT hm M (two d hd)).trans (mul_le_mul_of_nonneg_left (by linarith [k T (.inl rfl), k (2 * T) (.inr rfl)]) m0)
  have k : ∀ b, (b = T ∨ b = 2 * T) → A4 Z T b (m * T) (m * T) ≤ m * (2 * (m * (2 * x))) := fun b hb => by
    rw [rot, rot]; exact h2 b hb
  refine (widen hZ hT hm M M).trans ((mul_le_mul_of_nonneg_left (by linarith [k T (.inl rfl), k (2 * T) (.inr rfl)] : _ ≤ 2 * (m * (2 * (m * (2 * x))))) m0).trans_eq (by ring))

/-- If the box test holds at `L₀`, a box of length `T` or more with the other sides `m T` has a small number. -/
theorem long (hZ : SymSpec Z) {L₀ T m t : ℕ} (hL : 256 ≤ L₀) (h0 : A4 Z L₀ (2 * L₀) (2 * L₀) (2 * L₀) ≤ 0.058) (hT : 2 * L₀ ≤ T) (hm : 1 ≤ m) (ht : T ≤ t) :
    A4 Z t (m * T) (m * T) (m * T) ≤ 8 * (m : ℝ) ^ 3 * (2 * Real.exp (-((T : ℝ) / (100 * L₀)))) := by
  have M : 2 ≤ m * T := (show 2 ≤ T by omega).trans (Nat.le_mul_of_pos_left _ hm)
  refine (antitone (hZ.spec _ _ _ M M M) (show 2 ≤ T by omega) ht).trans (tile hZ (by omega) hm fun b c d hb hc hd => ?_)
  refine (inv_all hZ hL h0 (show L₀ ≤ T by omega) b c d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
  refine (phi_le_two_mul (Bs_pos L₀ T).le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
  have l0 : (0 : ℝ) < L₀ := by exact_mod_cast (show 0 < L₀ by omega)
  have t0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have e : 0.01 / (L₀ : ℝ) * T = T / (100 * L₀) := by field_simp; norm_num
  have c1 := cc_pos
  have c2 := div_pos cc_pos t0
  rw [e]; linarith only [c1, c2]

end YMGap.Tile
end
#print axioms YMGap.Tile.long

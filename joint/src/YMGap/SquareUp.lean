import SylInd

/-! # Only cubes

The box test compares a box with four sides `2 L` with its half. Cut the large box in all four directions instead. Each cut costs a number that is not negative, and the last one is the box test number. So the box test follows from a test with two cubes, `16 log Z(L) - log Z(2 L)`, where all four sides are equal (`square_up`). A constant per cell still cancels. Nothing is lost: if a box passes, the number of the cubes decays from twice its size on (`cube_decay`). -/

set_option autoImplicit false
noncomputable section
open Syl

namespace YMGap.Cube

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- The number of the cubes with sides `L` and `2 L`. -/
def cube (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) : ℝ := 16 * Real.log (Z L L L L) - Real.log (Z (2 * L) (2 * L) (2 * L) (2 * L))

lemma cut_nonneg (hZ : SymSpec Z) {t b c d : ℕ} (ht : 2 ≤ t) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) : 0 ≤ A4 Z t b c d := by
  have h := hZ.spec b c d hb hc hd
  unfold A4
  rw [h.A_eq ht]
  exact neg_nonneg.2 (Real.log_nonpos (h.P_pos ht).le (h.P_le_one ht))

/-- The four cuts. -/
theorem cuts (hZ : SymSpec Z) (L : ℕ) :
    cube Z L = 8 * A4 Z L L L L + 4 * A4 Z L L L (2 * L) + 2 * A4 Z L L (2 * L) (2 * L) + A4 Z L (2 * L) (2 * L) (2 * L) := by
  have e1 : Z L L L (2 * L) = Z (2 * L) L L L := by rw [hZ.s23, hZ.s12, hZ.s01]
  have e2 : Z L L (2 * L) (2 * L) = Z (2 * L) L L (2 * L) := by rw [hZ.s12, hZ.s01]
  have e3 : Z L (2 * L) (2 * L) (2 * L) = Z (2 * L) L (2 * L) (2 * L) := hZ.s01 _ _ _ _
  simp only [cube, A4, Af]
  rw [e1, e2, e3]; ring

/-- **The Square-Up Theorem.** The box test number is at most the number of the cubes. -/
theorem square_up (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) : A4 Z L (2 * L) (2 * L) (2 * L) ≤ cube Z L := by
  have a := cut_nonneg hZ hL hL hL hL
  have b := cut_nonneg hZ hL hL hL (by omega : 2 ≤ 2 * L)
  have c := cut_nonneg hZ hL hL (by omega : 2 ≤ 2 * L) (by omega : 2 ≤ 2 * L)
  rw [cuts hZ]; linarith

theorem cube_nonneg (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) : 0 ≤ cube Z L :=
  (cut_nonneg hZ hL (by omega) (by omega) (by omega)).trans (square_up hZ hL)

/-- **The converse.** If a box of size `L` passes, the number of the cubes decays from the size `2 L` on. -/
theorem cube_decay (hZ : SymSpec Z) {L : ℕ} (hL : 256 ≤ L) (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.058) {S : ℕ} (hS : 2 * L ≤ S) :
    cube Z S ≤ 30 * Real.exp (-((S : ℝ) / (100 * L))) := by
  have hInv : ∀ S, L ≤ S → Inv Z L S := by
    intro S hS
    induction S, hS using Nat.le_induction with
    | base => exact inv_base hZ hL h0
    | succ n hn ih => exact inv_step hZ (by omega) hn (by omega) ih
  have h := hInv S (by omega)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hS0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have q : phi (Bs L S) ≤ 2 * Real.exp (-((S : ℝ) / (100 * L))) := by
    refine (phi_le_two_mul (Bs_pos L S).le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le)
    have e1 : (0.01 / (L : ℝ)) * S = S / (100 * L) := by field_simp; norm_num
    rw [e1]; have := div_pos cc_pos hS0; linarith [cc_pos]
  have a := h S S S hS (by omega) hS (by omega) hS (by omega)
  have b := h S S (2 * S) hS (by omega) hS (by omega) (by omega) le_rfl
  have c := h S (2 * S) (2 * S) hS (by omega) (by omega) le_rfl (by omega) le_rfl
  have d := h (2 * S) (2 * S) (2 * S) (by omega) le_rfl (by omega) le_rfl (by omega) le_rfl
  rw [cuts hZ]; linarith

/-- **One cube against its bulk.** The logarithm of `Z` per cell falls with each doubling, and the number of the cubes is at most 16 times what the cube of side `L` has above any cube of side `2 ^ (k + 1) L`, for an equal number of cells. -/
theorem surplus (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) (k : ℕ) :
    cube Z L ≤ 16 * (Real.log (Z L L L L) - Real.log (Z (2 ^ (k + 1) * L) (2 ^ (k + 1) * L) (2 ^ (k + 1) * L) (2 ^ (k + 1) * L)) / 16 ^ (k + 1)) := by
  induction k with
  | zero => simp only [cube, zero_add, pow_one]; linarith
  | succ k ih =>
    refine ih.trans ?_
    have n := cube_nonneg hZ (L := 2 ^ (k + 1) * L) (hL.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    unfold cube at n
    rw [show 2 * (2 ^ (k + 1) * L) = 2 ^ (k + 1 + 1) * L by ring] at n
    have p : (0 : ℝ) < 16 ^ (k + 1) := by positivity
    have : Real.log (Z (2 ^ (k + 1 + 1) * L) (2 ^ (k + 1 + 1) * L) (2 ^ (k + 1 + 1) * L) (2 ^ (k + 1 + 1) * L)) / 16 ^ (k + 1 + 1)
        ≤ Real.log (Z (2 ^ (k + 1) * L) (2 ^ (k + 1) * L) (2 ^ (k + 1) * L) (2 ^ (k + 1) * L)) / 16 ^ (k + 1) := by
      rw [div_le_div_iff₀ (by positivity) p, pow_succ (16 : ℝ) (k + 1)]
      nlinarith [mul_nonneg p.le n]
    linarith

end YMGap.Cube
end
#print axioms YMGap.Cube.square_up
#print axioms YMGap.Cube.cube_decay
#print axioms YMGap.Cube.surplus

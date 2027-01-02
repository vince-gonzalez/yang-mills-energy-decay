import YMGap.TwoCubes
import YMGap.Climb

/-! # The number of the cubes as an integral, and a decoy

The derivative of the number of the cubes in `β` is the mean total action of the large cube less 16 times that of the small one, for an equal number of cells (`cube_deriv`). The number is zero at `β = 0`, so it is the integral of this excess (`ledger`).

The second part shows what is not enough. The symmetry of the sides and the spectral form in every direction, which are all that the box test uses, allow a function `Z` whose number never passes (`decoy`). So a proof that the cubes pass has to use more about the gauge field. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 Syl
noncomputable section
namespace YMGap.Cube

variable {d : ℕ} {G : UGroup d}

/-- **The excess**: the mean total action of the cube with sides `2 L`, less 16 times that of the cube with sides `L`. -/
def excess (G : UGroup d) (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  Climb.energy G β (cubeSides (2 * L)) - 16 * Climb.energy G β (cubeSides L)

theorem cube_deriv {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} [NeZero L] (hL : 2 ≤ L) : HasDerivAt (fun b => cube (SylWilson.Zw G b) L) (excess G β L) β := by
  have hZ := SylWilson.symSpec G hβ
  have a := Climb.log_deriv (G := G) β (cubeSides L) ((hZ.spec L L L hL hL hL).pos hL)
  have b := Climb.log_deriv (G := G) β (cubeSides (2 * L)) ((hZ.spec (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega)).pos (by omega))
  have h := (a.const_mul 16).sub b
  have e : excess G β L = 16 * -Climb.energy G β (cubeSides L) - -Climb.energy G β (cubeSides (2 * L)) := by unfold excess; ring
  rw [e]
  exact h

lemma cube_zero (L : ℕ) : cube (SylWilson.Zw G 0) L = 0 := by
  have z : ∀ N : Fin 4 → ℕ, ZqG G 0 N = 1 := fun N => by
    unfold ZqG
    split_ifs with h
    · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
      have b := partition_bounds (G := G) (Site := QTorus N) (β := 0) le_rfl
      simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero] at b
      exact le_antisymm b.2 b.1
    · rfl
  simp only [cube, SylWilson.Zw, z, Real.log_one]; norm_num

/-- The excess is bounded between two couplings by the change of the number: if it is at most `C` from `b₀` to `b₁`, the number grows by at most `C (b₁ - b₀)`. -/
theorem ledger_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) {b₀ b₁ C : ℝ} (h0 : 0 ≤ b₀) (h1 : b₀ ≤ b₁) (h : ∀ β, b₀ < β → β < b₁ → excess G β L ≤ C) :
    cube (SylWilson.Zw G b₁) L ≤ cube (SylWilson.Zw G b₀) L + C * (b₁ - b₀) := by
  have D : ∀ x ∈ Set.Icc b₀ b₁, HasDerivAt (fun b => cube (SylWilson.Zw G b) L) (excess G x L) x := fun x hx => cube_deriv (h0.trans hx.1) hL
  have k := (convex_Icc b₀ b₁).image_sub_le_mul_sub_of_deriv_le (f := fun b => cube (SylWilson.Zw G b) L) (C := C)
    (fun x hx => (D x hx).continuousAt.continuousWithinAt) (fun x hx => (D x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(D x (interior_subset hx)).deriv]; rw [interior_Icc] at hx; exact h x hx.1 hx.2)
    b₀ (Set.left_mem_Icc.2 h1) b₁ (Set.right_mem_Icc.2 h1) h1
  linarith

/-- **The Ledger Theorem.** The number of the cubes is the integral of the excess from zero coupling on, whenever the excess can be integrated. -/
theorem ledger {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (hi : IntervalIntegrable (fun b => excess G b L) volume 0 β) :
    cube (SylWilson.Zw G β) L = ∫ b in (0 : ℝ)..β, excess G b L := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun b => cube (SylWilson.Zw G b) L) (fun x hx => cube_deriv (by rw [Set.uIcc_of_le hβ] at hx; exact hx.1) hL) hi, cube_zero, sub_zero]

/-- **The Decoy Theorem.** Symmetry and the spectral form in every direction do not give a passing cube at any size. -/
theorem decoy : ∃ Z : ℕ → ℕ → ℕ → ℕ → ℝ, SymSpec Z ∧ ∀ L, 10 < cube Z L ∧ 0.058 < A4 Z L (2 * L) (2 * L) (2 * L) := by
  refine ⟨fun _ _ _ _ => 2, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => ⟨Bool, fun _ => 1, true, fun _ => zero_le_one, fun _ => le_rfl, one_pos, fun t _ => ?_⟩⟩, fun L => ?_⟩
  · have h := hasSum_fintype fun _ : Bool => (1 : ℝ) ^ t
    simpa [one_add_one_eq_two] using h
  · have l := Real.log_two_gt_d9
    constructor
    · simp only [cube]; linarith
    · simp only [A4, Af]; linarith

end YMGap.Cube
end
#print axioms YMGap.Cube.cube_deriv
#print axioms YMGap.Cube.ledger_le
#print axioms YMGap.Cube.ledger
#print axioms YMGap.Cube.decoy

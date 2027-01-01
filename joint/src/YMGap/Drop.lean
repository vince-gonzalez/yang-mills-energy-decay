import YMGap.Climb

/-! # What convexity gives for the jump

The jump is the derivative of the box test number in `β`. For every gauge group it is at most the number over `h`, plus twice the drop of the mean action of the half box over a step `h`. -/

set_option autoImplicit false
set_option maxHeartbeats 40000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.FullWidth YMGap.Climb Syl
noncomputable section
namespace YMGap.Scale

section Tangent
variable {d : ℕ} {G : UGroup d} {X : Type} [Lattice4D X] [Fintype X]

/-- The logarithm of the partition function lies above its tangents. -/
lemma tangent {b : ℝ} (b' : ℝ) (Z0 : 0 < partitionG G (Site := X) b) :
    Real.log (partitionG G (Site := X) b) - (b' - b) * ((∫ U : GaugeConfig G X, boltz b U * act U ∂(haarConfigG G (Site := X))) / partitionG G (Site := X) b) ≤ Real.log (partitionG G (Site := X) b') := by
  set E := ∫ U : GaugeConfig G X, boltz b U * act U ∂(haarConfigG G (Site := X)) with hE
  set Z := partitionG G (Site := X) b with hZ
  set m := -((b' - b) * (E / Z)) with hm
  have int : ∀ {g : GaugeConfig G X → ℝ}, Continuous g → Integrable g (haarConfigG G (Site := X)) := fun {g} c => by
    obtain ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    exact Integrable.of_bound c.aestronglyMeasurable C (Eventually.of_forall fun x => h x trivial)
  have cb := continuous_boltz (G := G) (Site := X)
  have ca := act_cont (G := G) (X := X)
  have pt : ∀ U : GaugeConfig G X, Real.exp m * ((1 - m) * boltz b U - (b' - b) * (boltz b U * act U)) ≤ boltz b' U := fun U => by
    have e : boltz b' U = boltz b U * (Real.exp m * Real.exp (-((b' - b) * act U) - m)) := by
      show Real.exp (-(b' * act U)) = Real.exp (-(b * act U)) * _
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have p : 0 ≤ boltz b U * Real.exp m := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have q := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-((b' - b) * act U) - m)) p
    rw [e]; refine le_trans (le_of_eq ?_) (q.trans_eq ?_) <;> ring
  have i0 : Integrable (fun U : GaugeConfig G X => Real.exp m * ((1 - m) * boltz b U - (b' - b) * (boltz b U * act U))) (haarConfigG G (Site := X)) := int (continuous_const.mul ((continuous_const.mul (cb b)).sub (continuous_const.mul ((cb b).mul ca))))
  have I : ∫ U : GaugeConfig G X, Real.exp m * ((1 - m) * boltz b U - (b' - b) * (boltz b U * act U)) ∂(haarConfigG G (Site := X)) ≤ ∫ U : GaugeConfig G X, boltz b' U ∂(haarConfigG G (Site := X)) := integral_mono i0 (int (cb b')) pt
  have i1 : Integrable (fun U : GaugeConfig G X => (1 - m) * boltz b U) (haarConfigG G (Site := X)) := (int (cb b)).const_mul _
  have i2 : Integrable (fun U : GaugeConfig G X => (b' - b) * (boltz b U * act U)) (haarConfigG G (Site := X)) := (int ((cb b).mul ca)).const_mul _
  rw [integral_const_mul, integral_sub i1 i2, integral_const_mul, integral_const_mul] at I
  change Real.exp m * ((1 - m) * Z - (b' - b) * E) ≤ partitionG G (Site := X) b' at I
  have s : (1 - m) * Z - (b' - b) * E = Z := by rw [hm]; field_simp; ring
  rw [s] at I
  have := Real.log_le_log (mul_pos (Real.exp_pos _) Z0) I
  rw [Real.log_mul (Real.exp_pos _).ne' Z0.ne', Real.log_exp] at this
  linarith
end Tangent

variable {d : ℕ} {G : UGroup d}

lemma tangent_q (b b' : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z0 : 0 < ZqG G b N) : Real.log (ZqG G b N) - (b' - b) * energy G b N ≤ Real.log (ZqG G b' N) := by
  have h := tangent (G := G) (X := QTorus N) b' (by rw [← Zq_eq]; exact Z0)
  rw [← Zq_eq, ← Zq_eq] at h
  exact h

/-- The mean total action of the half box. -/
def half (G : UGroup d) (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  haveI : ∀ μ, NeZero ((![L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) := fun μ => ⟨by have := NeZero.pos L; fin_cases μ <;> simp <;> omega⟩
  energy G β ![L, 2 * L, 2 * L, 2 * L]

/-- **The Drop Bound.** For every gauge group the jump is at most the number over `h` plus twice the drop of the mean action of the half box. -/
theorem drop {β h : ℝ} (h0 : 0 < h) (hh : h ≤ β) {L : ℕ} [NeZero L] (hL : 2 ≤ L) : jump G β L ≤ num G β L / h + 2 * (half G (β - h) L - half G β L) := by
  haveI : ∀ μ, NeZero ((![2 * L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) := fun μ => ⟨by have := NeZero.pos L; fin_cases μ <;> simp <;> omega⟩
  haveI : ∀ μ, NeZero ((![L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) := fun μ => ⟨by have := NeZero.pos L; fin_cases μ <;> simp <;> omega⟩
  have sp := fun b (hb : (0 : ℝ) ≤ b) => (SylWilson.symSpec G hb).spec (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega)
  have b0 : 0 ≤ β - h := by linarith
  have t1 := tangent_q (G := G) β (β - h) ![2 * L, 2 * L, 2 * L, 2 * L] ((sp β (by linarith)).pos (by omega))
  have t2 := tangent_q (G := G) (β - h) β ![L, 2 * L, 2 * L, 2 * L] ((sp _ b0).pos hL)
  have n0 : 0 ≤ 2 * Real.log (ZqG G (β - h) ![L, 2 * L, 2 * L, 2 * L]) - Real.log (ZqG G (β - h) ![2 * L, 2 * L, 2 * L, 2 * L]) := sub_nonneg.2 (number_nonneg (sp _ b0) hL)
  have n1 : num G β L = 2 * Real.log (ZqG G β ![L, 2 * L, 2 * L, 2 * L]) - Real.log (ZqG G β ![2 * L, 2 * L, 2 * L, 2 * L]) := rfl
  have j : jump G β L = energy G β ![2 * L, 2 * L, 2 * L, 2 * L] - 2 * half G β L := rfl
  have e1 : half G (β - h) L = energy G (β - h) ![L, 2 * L, 2 * L, 2 * L] := rfl
  rw [← e1] at t2
  have : h * jump G β L ≤ num G β L + 2 * h * (half G (β - h) L - half G β L) := by rw [j, n1]; nlinarith
  rw [div_add' _ _ _ h0.ne', le_div_iff₀ h0]
  linarith

/-- At each size the box test holds near `β = 0`. -/
theorem start {L : ℕ} [NeZero L] (hL : 2 ≤ L) : ∃ b₀ : ℝ, 0 < b₀ ∧ num G b₀ L ≤ 0.058 := by
  have c := (num_deriv (G := G) (β := 0) le_rfl hL).continuousAt
  have z : num G 0 L < 0.058 := by rw [num_zero]; norm_num
  have e : ∀ᶠ b in nhds (0 : ℝ), num G b L < 0.058 := c.eventually_lt_const z
  obtain ⟨b, hb, h⟩ := ((e.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  exact ⟨b, h, hb.le⟩

end YMGap.Scale
end
#print axioms YMGap.Scale.drop
#print axioms YMGap.Scale.start

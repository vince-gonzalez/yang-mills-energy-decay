import YMGap.Settling
import YMGap.SquareUp

/-! # The Clay problem with two cubes

The box inequality is equivalent to an inequality for two cubes of bounded physical size (`cube_iff_box`). For the limit of zero mesh the two cubes can be treated apart: each has its own block rules and its own constant per cell, and only an upper bound for the difference of the constants is needed (`settled_cubes`). The convergence and the inequality are not proved here. -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter Syl
open scoped Topology
open YangMillsMassGap.G5A (UGroup GaugeConfig)
open YMGap.Template

namespace YMGap.Cube

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- The cube inequality: at infinitely many periods and meshes, two cubes of bounded physical size have a number of at most `0.058`. It is open. -/
def CubeInequality (run : Construction g) : Prop :=
  ∃ ell : ℝ, 0 < ell ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    ∃ L : ℕ, 256 ≤ L ∧ run.family.mesh N * L ≤ ell ∧ cube (SylWilson.Zw (PublicBridge.toUGroup g) (run.family.beta N p)) L ≤ 0.058

/-- **Cubes are enough, and nothing is lost.** -/
theorem cube_iff_box {run : Construction g} (hR : run.Realizes B) : CubeInequality run ↔ Clay.BoxInequality run := by
  have pos := SpeedLock.beta_large hR 1
  constructor
  · rintro ⟨ell, e0, h⟩
    refine ⟨ell, e0, h.mono fun p hp => (hp.and_eventually pos).mono fun N ⟨⟨L, L256, hl, hc⟩, hb⟩ => ⟨L, L256, hl, ?_⟩⟩
    have b0 : 0 ≤ run.family.beta N p := by linarith [hb p]
    have z := (square_up (SylWilson.symSpec (PublicBridge.toUGroup g) b0) (by omega : 2 ≤ L)).trans hc
    exact z
  · rintro ⟨ell, e0, h⟩
    refine ⟨700 * ell, by positivity, h.mono fun p hp => (hp.and_eventually pos).mono fun N ⟨⟨L, L256, hl, hc⟩, hb⟩ => ⟨700 * L, by omega, ?_, ?_⟩⟩
    · push_cast; linarith
    have b0 : 0 ≤ run.family.beta N p := by linarith [hb p]
    have L0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have z := cube_decay (SylWilson.symSpec (PublicBridge.toUGroup g) b0) L256 hc (S := 700 * L) (by omega)
    have e : ((700 * L : ℕ) : ℝ) / (100 * L) = 7 := by push_cast; field_simp; norm_num
    rw [e] at z
    have x : Real.exp (-7) ≤ 0.0019 := by
      have o := Real.exp_one_gt_d9
      have s : (2.7 : ℝ) ^ 7 ≤ Real.exp 7 := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith) 7
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      exact le_trans (by norm_num) s
    linarith

/-- The sides of the small cube. -/
abbrev cubeSides (Y : ℕ) : Fin 4 → ℕ := ![Y, Y, Y, Y]

instance cube_ne (Y : ℕ) [h : NeZero Y] : ∀ μ, NeZero (cubeSides Y μ) := fun μ => ⟨by have := h.ne; fin_cases μ <;> simpa [cubeSides] using this⟩

/-- Along some sequence of meshes `φ` the blocked weights converge in the cube with sides `Y` and in the cube with sides `2 Y`. Each cube has its own rules and its own constants per cell, `c N` and `c' N`. The cost `16 Y^4 (c N - c' N)` is at most `δ` in the end, and the number of the limits plus `δ` is below `0.058`. It is open. -/
def Settled (run : Construction g) (Y : ℕ) [NeZero Y] : Prop :=
  ∃ᶠ p in atTop, ∃ (φ : ℕ → ℕ) (rs rs' : ℕ → List (Rule (PublicBridge.toUGroup g))) (c c' : ℕ → ℝ) (w : GaugeConfig (PublicBridge.toUGroup g) (R5.QTorus (cubeSides Y)) → ℝ) (W : GaugeConfig (PublicBridge.toUGroup g) (R5.QTorus (Erosion.fullSides Y)) → ℝ) (δ : ℝ),
    Tendsto φ atTop atTop ∧ (∀ N, sides (rs N) = (run.family.denominator (φ N)).val ∧ sides (rs' N) = (run.family.denominator (φ N)).val) ∧
    Erosion.Settles (PublicBridge.toUGroup g) (fun N => run.family.beta (φ N) p) rs (cubeSides Y) c ((Y : ℝ) ^ 4) w ∧
    Erosion.Settles (PublicBridge.toUGroup g) (fun N => run.family.beta (φ N) p) rs' (Erosion.fullSides Y) c' (16 * (Y : ℝ) ^ 4) W ∧
    0 < ∫ V, w V ∂(G5B.haarConfigG _ (Site := R5.QTorus (cubeSides Y))) ∧ 0 < ∫ V, W V ∂(G5B.haarConfigG _ (Site := R5.QTorus (Erosion.fullSides Y))) ∧
    (∀ᶠ N in atTop, 16 * (Y : ℝ) ^ 4 * (c N - c' N) ≤ δ) ∧
    16 * Real.log (∫ V, w V ∂(G5B.haarConfigG _ (Site := R5.QTorus (cubeSides Y)))) - Real.log (∫ V, W V ∂(G5B.haarConfigG _ (Site := R5.QTorus (Erosion.fullSides Y)))) + δ < 0.058

/-- **Two cubes, each on its own.** -/
theorem settled_cubes {run : Construction g} {Y : ℕ} [NeZero Y] (h : Settled run Y) : CubeInequality run := by
  have Y0 : (0 : ℝ) < Y := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)
  refine ⟨Y, Y0, h.mono fun p ⟨φ, rs, rs', c, c', w, W, δ, hφ, e, hh, hf, z0, Z0, cost, pass⟩ => hφ.frequently (Eventually.frequently ?_)⟩
  have eh : ∀ k : ℕ, (fun μ => cubeSides Y μ * k) = ![Y * k, Y * k, Y * k, Y * k] := fun k => by
    funext μ; fin_cases μ <;> simp [cubeSides]
  have ef : ∀ k : ℕ, (fun μ => Erosion.fullSides Y μ * k) = ![2 * (Y * k), 2 * (Y * k), 2 * (Y * k), 2 * (Y * k)] := fun k => by
    funext μ; fin_cases μ <;> simp [Erosion.fullSides, mul_assoc]
  have pos : ∀ N (r : List (Rule (PublicBridge.toUGroup g))) (s : Fin 4 → ℕ) [∀ μ, NeZero (s μ)], 0 < R5.ZqG (PublicBridge.toUGroup g) (run.family.beta (φ N) p) fun μ => s μ * sides r := fun N r s _ => by
    have q := weights (G := PublicBridge.toUGroup g) (run.family.beta (φ N) p) (run.family.beta (φ N) p) r r s
    have : NeZero (G5B.haarConfigG (PublicBridge.toUGroup g) (Site := R5.QTorus s)) := ⟨q.ne⟩
    rw [q.eq]; exact integral_exp_pos q.old
  have t := (((hh.total.log z0.ne').const_mul 16).sub (hf.total.log Z0.ne')).add_const δ
  filter_upwards [t.eventually_lt_const pass, cost, hφ.eventually (run.family.denominatorStrict.tendsto_atTop.eventually_ge_atTop (256 : ℕ+))] with N hN hc h256
  have D : 256 ≤ (run.family.denominator (φ N)).val := by exact_mod_cast h256
  have d0 : ((run.family.denominator (φ N)).val : ℝ) ≠ 0 := by exact_mod_cast (run.family.denominator (φ N)).pos.ne'
  refine ⟨Y * (run.family.denominator (φ N)).val, D.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))), le_of_eq ?_, ?_⟩
  · show ((run.family.denominator (φ N)).val : ℝ)⁻¹ * _ = _
    push_cast; field_simp [d0]
  · rw [Real.log_mul (Real.exp_pos _).ne' (pos N (rs N) (cubeSides Y)).ne', Real.log_mul (Real.exp_pos _).ne' (pos N (rs' N) (Erosion.fullSides Y)).ne', Real.log_exp, Real.log_exp, eh, ef, (e N).1, (e N).2] at hN
    show 16 * Real.log (R5.ZqG (PublicBridge.toUGroup g) (run.family.beta (φ N) p) ![_, _, _, _]) - Real.log (R5.ZqG (PublicBridge.toUGroup g) (run.family.beta (φ N) p) ![_, _, _, _]) ≤ 0.058
    linarith

/-- **Existence and two cubes give the Clay problem.** Neither is proved here. -/
theorem clay_of_cubes (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧ (CubeInequality run ∨ ∃ (Y : ℕ) (_ : NeZero Y), Settled run Y)) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, hR, s | ⟨Y, _, s⟩⟩ := h g hg
    · exact ⟨B, run, hR, (cube_iff_box hR).1 s⟩
    · exact ⟨B, run, hR, (cube_iff_box hR).1 (settled_cubes s)⟩

end YMGap.Cube
end
#print axioms YMGap.Cube.cube_iff_box
#print axioms YMGap.Cube.settled_cubes
#print axioms YMGap.Cube.clay_of_cubes

import YMGap.Mould

/-! # No rate is needed if the blocked weights converge

Fix one box of whole physical size `Y`, its half, and one period for the coupling. Suppose that as the mesh goes to zero the blocked weights converge in both boxes, after division by `exp (c_N * cells)` with the same constant `c_N` per cell in both. Then the box test number converges, and the limit does not see the constants (`settling`). So one inequality for the limit is enough (`settled_box`): no rate of convergence, no sum over the meshes, and no passing box on a lattice. The convergence and the inequality are not proved here. -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology
open YangMillsMassGap.G5A (UGroup GaugeConfig)
open YMGap.Template

namespace YMGap.Erosion

/-- The number of two sequences of positive integrals converges, and a constant per cell has no effect. -/
theorem settling {zh zf c : ℕ → ℝ} {v z Z : ℝ} (ph : ∀ N, 0 < zh N) (pf : ∀ N, 0 < zf N) (z0 : 0 < z) (Z0 : 0 < Z)
    (half : Tendsto (fun N => Real.exp (-(c N * v)) * zh N) atTop (𝓝 z)) (full : Tendsto (fun N => Real.exp (-(c N * (2 * v))) * zf N) atTop (𝓝 Z)) :
    Tendsto (fun N => 2 * Real.log (zh N) - Real.log (zf N)) atTop (𝓝 (2 * Real.log z - Real.log Z)) := by
  refine (((half.log z0.ne').const_mul 2).sub (full.log Z0.ne')).congr fun N => ?_
  rw [Real.log_mul (Real.exp_pos _).ne' (ph N).ne', Real.log_mul (Real.exp_pos _).ne' (pf N).ne', Real.log_exp, Real.log_exp]
  ring

/-- Blocked weights in the box with the sides `s` converge at each field to `w`, after division by `exp (c_N * cells)`, and stay below one bound. -/
structure Settles {d : ℕ} (G : UGroup d) (β : ℕ → ℝ) (rs : ℕ → List (Rule G)) (s : Fin 4 → ℕ) [∀ μ, NeZero (s μ)] (c : ℕ → ℝ) (cells : ℝ) (w : GaugeConfig G (R5.QTorus s) → ℝ) : Prop where
  lim : ∀ V, Tendsto (fun N => Real.exp (-(c N * cells)) * blocked (β N) (rs N) s V) atTop (𝓝 (w V))
  bound : ∃ K, ∀ N V, Real.exp (-(c N * cells)) * blocked (β N) (rs N) s V ≤ K

lemma Settles.total {d : ℕ} {G : UGroup d} {β : ℕ → ℝ} {rs : ℕ → List (Rule G)} {s : Fin 4 → ℕ} [∀ μ, NeZero (s μ)] {c : ℕ → ℝ} {cells : ℝ} {w : GaugeConfig G (R5.QTorus s) → ℝ} (h : Settles G β rs s c cells w) :
    Tendsto (fun N => Real.exp (-(c N * cells)) * R5.ZqG G (β N) fun μ => s μ * sides (rs N)) atTop (𝓝 (∫ V, w V ∂(G5B.haarConfigG G (Site := R5.QTorus s)))) := by
  obtain ⟨K, k⟩ := h.bound
  have t := tendsto_integral_of_dominated_convergence (μ := G5B.haarConfigG G (Site := R5.QTorus s)) (F := fun N V => Real.exp (-(c N * cells)) * blocked (β N) (rs N) s V) (f := w) (fun _ => K)
    (fun N => ((blocked_nice (β N) (rs N) s).meas.const_mul _).aestronglyMeasurable) (integrable_const K)
    (fun N => Filter.Eventually.of_forall fun V => by
      obtain ⟨a, a0, l⟩ := (blocked_nice (β N) (rs N) s).low
      rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (a0.trans_le (l V))).le]; exact k N V)
    (Filter.Eventually.of_forall h.lim)
  refine t.congr fun N => ?_
  rw [integral_const_mul, blocked_total]

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- The blocked weights converge in the half box and in the full box of size `Y`, with one constant per cell for both, and the number of the limit is below `0.058`. It is open. -/
def Settled (run : Construction g) (Y : ℕ) [NeZero Y] : Prop :=
  ∃ᶠ p in atTop, ∃ (rs : ℕ → List (Rule (PublicBridge.toUGroup g))) (c : ℕ → ℝ) (w : GaugeConfig (PublicBridge.toUGroup g) (R5.QTorus (halfSides Y)) → ℝ) (W : GaugeConfig (PublicBridge.toUGroup g) (R5.QTorus (fullSides Y)) → ℝ),
    (∀ N, sides (rs N) = (run.family.denominator N).val) ∧
    Settles (PublicBridge.toUGroup g) (fun N => run.family.beta N p) rs (halfSides Y) c (8 * (Y : ℝ) ^ 4) w ∧
    Settles (PublicBridge.toUGroup g) (fun N => run.family.beta N p) rs (fullSides Y) c (2 * (8 * (Y : ℝ) ^ 4)) W ∧
    0 < ∫ V, w V ∂(G5B.haarConfigG _ (Site := R5.QTorus (halfSides Y))) ∧ 0 < ∫ V, W V ∂(G5B.haarConfigG _ (Site := R5.QTorus (fullSides Y))) ∧
    2 * Real.log (∫ V, w V ∂(G5B.haarConfigG _ (Site := R5.QTorus (halfSides Y)))) - Real.log (∫ V, W V ∂(G5B.haarConfigG _ (Site := R5.QTorus (fullSides Y)))) < 0.058

/-- **The Settling Theorem.** If the blocked weights converge and the limit passes, the box inequality holds. -/
theorem settled_box {run : Construction g} {Y : ℕ} [NeZero Y] (h : Settled run Y) : Clay.BoxInequality run := by
  have Y0 : (0 : ℝ) < Y := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)
  refine ⟨Y, Y0, h.mono fun p ⟨rs, c, w, W, e, hh, hf, z0, Z0, pass⟩ => Eventually.frequently ?_⟩
  have eh : ∀ k : ℕ, (fun μ => halfSides Y μ * k) = ![Y * k, 2 * (Y * k), 2 * (Y * k), 2 * (Y * k)] := fun k => by
    funext μ; fin_cases μ <;> simp [halfSides, mul_assoc]
  have ef : ∀ k : ℕ, (fun μ => fullSides Y μ * k) = ![2 * (Y * k), 2 * (Y * k), 2 * (Y * k), 2 * (Y * k)] := fun k => by
    funext μ; fin_cases μ <;> simp [fullSides, mul_assoc]
  have pos : ∀ N (s : Fin 4 → ℕ) [∀ μ, NeZero (s μ)], 0 < R5.ZqG (PublicBridge.toUGroup g) (run.family.beta N p) fun μ => s μ * sides (rs N) := fun N s _ => by
    have q := weights (G := PublicBridge.toUGroup g) (run.family.beta N p) (run.family.beta N p) (rs N) (rs N) s
    have : NeZero (G5B.haarConfigG (PublicBridge.toUGroup g) (Site := R5.QTorus s)) := ⟨q.ne⟩
    rw [q.eq]; exact integral_exp_pos q.old
  have t := settling (fun N => pos N (halfSides Y)) (fun N => pos N (fullSides Y)) z0 Z0 hh.total hf.total
  filter_upwards [t.eventually_lt_const pass, run.family.denominatorStrict.tendsto_atTop.eventually_ge_atTop (256 : ℕ+)] with N hN h256
  have D : 256 ≤ (run.family.denominator N).val := by exact_mod_cast h256
  have d0 : ((run.family.denominator N).val : ℝ) ≠ 0 := by exact_mod_cast (run.family.denominator N).pos.ne'
  refine ⟨Y * (run.family.denominator N).val, D.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))), le_of_eq ?_, ?_⟩
  · show ((run.family.denominator N).val : ℝ)⁻¹ * _ = _
    push_cast; field_simp [d0]
  · rw [eh, ef, e N] at hN
    have z : Climb.num (PublicBridge.toUGroup g) (run.family.beta N p) (Y * (run.family.denominator N).val) ≤ 0.058 := hN.le
    exact z

/-- **Existence, convergence of the blocked weights in one box and its half, and one inequality for the limit give the Clay problem.** None of them is proved here. -/
theorem clay_of_settled (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g) (Y : ℕ) (_ : NeZero Y), run.Realizes B ∧ Settled run Y) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, Y, _, hR, s⟩ := h g hg
    exact ⟨B, run, hR, settled_box s⟩

end YMGap.Erosion
end
#print axioms YMGap.Erosion.settling
#print axioms YMGap.Erosion.Settles.total
#print axioms YMGap.Erosion.settled_box
#print axioms YMGap.Erosion.clay_of_settled

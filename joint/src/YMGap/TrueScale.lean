import YMGap.Scale
import YMGap.Clay

/-! # One local inequality and the Clay problem

The climb at the true rate gives a box of bounded physical size that passes the test, if the lattice spacing falls with `β` at the rate in the bound for the jump. Together with existence this gives the Clay problem. Neither hypothesis is proved here. -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.TrueScale

variable {g : GaugeGroup}

/-- **The jump condition.** From some `b₀` on, where the box test holds at one size, the derivative of the box test number `A` in `β` is at most `r(β) A (l + c √l)` with `l = log (1/A)`, at all sizes where the test holds. And for infinitely many periods and meshes the
lattice spacing is at most a constant times `exp (-R β)`, where `R' = r`. Both parts are open. -/
def JumpCondition (run : Construction g) : Prop :=
  ∃ (b₀ c K : ℝ) (R r : ℝ → ℝ), 0 ≤ b₀ ∧ 0 ≤ c ∧ (∀ x, b₀ ≤ x → HasDerivAt R (r x) x) ∧ (∀ x, b₀ ≤ x → 0 ≤ r x) ∧
    (∃ L₀ : ℕ, 256 ≤ L₀ ∧ Climb.num (PublicBridge.toUGroup g) b₀ L₀ ≤ 0.058) ∧
    (∀ x, b₀ ≤ x → ∀ s : ℕ, ∀ _ : NeZero s, 256 ≤ s → Climb.num (PublicBridge.toUGroup g) x s ≤ 0.058 →
      Climb.jump (PublicBridge.toUGroup g) x s ≤ r x * Scale.pace c (Climb.num (PublicBridge.toUGroup g) x s)) ∧
    ∃ᶠ p in atTop, ∃ᶠ N in atTop, b₀ ≤ run.family.beta N p ∧ run.family.mesh N ≤ K * Real.exp (-R (run.family.beta N p))

theorem box_of_jump {run : Construction g} (h : JumpCondition run) : Clay.BoxInequality run := by
  obtain ⟨b₀, c, K, R, r, h0, c0, dR, r0, ⟨L₀, hL, pass⟩, bound, often⟩ := h
  obtain ⟨M, M0, hM⟩ := Scale.bounded_size h0 c0 dR r0 hL pass bound
  refine ⟨max K 1 * M, mul_pos (lt_max_of_lt_right one_pos) M0, often.mono fun p hp => hp.mono fun N ⟨hb, hm⟩ => ?_⟩
  obtain ⟨s, h256, hs, hn⟩ := hM _ hb
  refine ⟨s, h256, ?_, ?_⟩
  · calc run.family.mesh N * s ≤ K * Real.exp (-R (run.family.beta N p)) * s := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
      _ = K * (Real.exp (-R (run.family.beta N p)) * s) := by ring
      _ ≤ max K 1 * (Real.exp (-R (run.family.beta N p)) * s) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (le_max_of_le_right zero_le_one)
  · exact hn

/-- **Existence and the jump condition give the Clay problem.** Neither is proved here. -/
theorem clay_of_jump (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧ JumpCondition run) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, hR, hc⟩ := h g hg
    exact ⟨B, run, hR, box_of_jump hc⟩

end YMGap.TrueScale
end
#print axioms YMGap.TrueScale.box_of_jump
#print axioms YMGap.TrueScale.clay_of_jump

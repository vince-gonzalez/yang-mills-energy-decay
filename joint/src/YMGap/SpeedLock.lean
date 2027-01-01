import YMGap.TrueScale
import YMGap.Small
import YMGap.Tempo

/-! # The rate is forced

The existence theorem gives `β / log (1/mesh) → 2 b`, with the one-loop coefficient `b`. So the rate `r` in the bound for the jump cannot be eventually below `1/(2b)` by a fixed amount, and the condition on the lattice spacing fails if `r` is eventually above `1/(2b)` by a fixed amount. If `r` has a limit, both
conditions together force the limit `1/(2b)`. Neither condition is proved here. -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.SpeedLock

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- The bound for the jump from `b₀` on with rate `r = R'`, and a start at `b₀`. Nothing in it depends on the lattice spacing. -/
structure JumpBound (g : GaugeGroup) (b₀ c : ℝ) (R r : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ b₀
  const : 0 ≤ c
  deriv : ∀ x, b₀ ≤ x → HasDerivAt R (r x) x
  rate : ∀ x, b₀ ≤ x → 0 ≤ r x
  start : ∃ L₀ : ℕ, 256 ≤ L₀ ∧ Climb.num (PublicBridge.toUGroup g) b₀ L₀ ≤ 0.058
  bound : ∀ x, b₀ ≤ x → ∀ s : ℕ, ∀ _ : NeZero s, 256 ≤ s → Climb.num (PublicBridge.toUGroup g) x s ≤ 0.058 →
    Climb.jump (PublicBridge.toUGroup g) x s ≤ r x * Scale.pace c (Climb.num (PublicBridge.toUGroup g) x s)

theorem condition {run : Construction g} {b₀ c : ℝ} {R r : ℝ → ℝ} (h : JumpBound g b₀ c R r) (k : Spacing run b₀ R) : TrueScale.JumpCondition run := by
  obtain ⟨K, k⟩ := k
  exact ⟨b₀, c, K, R, r, h.nonneg, h.const, h.deriv, h.rate, h.start, h.bound, k⟩

/-- **No slow rate.** If the theory exists, the bound for the jump is false for every rate that is eventually at most `ρ < 1/(2b)`: a box of physical size tending to zero would pass the test. -/
theorem no_slow_jump {run : Construction g} (hR : run.Realizes B) {b₀ c x₁ ρ : ℝ} {R r : ℝ → ℝ} (h : JumpBound g b₀ c R r)
    (hr : ∀ x, x₁ ≤ x → r x ≤ ρ) (hρ : ρ * (2 * wilsonOneLoop B) < 1) : False := by
  obtain ⟨L₀, hL, pass⟩ := h.start
  obtain ⟨M, M0, hM⟩ := Scale.bounded_size h.nonneg h.const h.deriv h.rate hL pass h.bound
  obtain ⟨ell, l0, fail⟩ := Small.small_boxes_fail hR
  have ρ0 : 0 ≤ ρ := (h.rate _ (le_max_left b₀ x₁)).trans (hr _ (le_max_right b₀ x₁))
  have S := slow hR (x₁ := max b₀ x₁) (fun x hx => h.deriv x ((le_max_left _ _).trans hx)) (fun x hx => hr x ((le_max_right _ _).trans hx)) ρ0 hρ (div_pos l0 M0)
  obtain ⟨p, hp⟩ := fail.exists
  obtain ⟨N, f, hs, hb⟩ := (hp.and (S.and (beta_large hR b₀))).exists
  obtain ⟨s, h256, hm, hn⟩ := hM _ (hb p)
  refine f s h256 ?_ hn
  have e : Real.exp (R (run.family.beta N p)) * Real.exp (-R (run.family.beta N p)) = 1 := by rw [← Real.exp_add]; simp
  calc run.family.mesh N * s = run.family.mesh N * Real.exp (R (run.family.beta N p)) * (Real.exp (-R (run.family.beta N p)) * s) := by
        linear_combination (-(run.family.mesh N * s)) * e
    _ ≤ ell / M * M := mul_le_mul (hs p) hm (by positivity) (by positivity)
    _ = ell := div_mul_cancel₀ _ M0.ne'

/-- **The rate is forced.** If the bound for the jump and the condition on the spacing hold, and the rate has a limit, the limit is `1/(2b)`. -/
theorem speed_lock {run : Construction g} (hR : run.Realizes B) {b₀ c ρ : ℝ} {R r : ℝ → ℝ} (h : JumpBound g b₀ c R r) (k : Spacing run b₀ R)
    (lim : Tendsto r atTop (𝓝 ρ)) : ρ * (2 * wilsonOneLoop B) = 1 := by
  have b := (law hR).1
  have b2 : 0 < 2 * wilsonOneLoop B := by positivity
  rcases lt_trichotomy (ρ * (2 * wilsonOneLoop B)) 1 with lt | eq | gt
  · exfalso
    obtain ⟨σ, h1, h2⟩ := exists_between ((lt_div_iff₀ b2).2 lt)
    obtain ⟨x₁, hx⟩ := eventually_atTop.1 (lim.eventually_lt_const h1)
    exact no_slow_jump hR h (fun x hh => (hx x hh).le) ((lt_div_iff₀ b2).1 h2)
  · exact eq
  · exfalso
    obtain ⟨σ, h1, h2⟩ := exists_between ((div_lt_iff₀ b2).2 gt)
    obtain ⟨x₁, hx⟩ := eventually_atTop.1 (lim.eventually_const_lt h2)
    exact no_fast_spacing hR (x₁ := max b₀ x₁) (fun x hh => h.deriv x ((le_max_left _ _).trans hh)) (fun x hh => (hx x ((le_max_right _ _).trans hh)).le) ((div_lt_iff₀ b2).1 h1) k

end YMGap.SpeedLock
end
#print axioms YMGap.SpeedLock.condition
#print axioms YMGap.SpeedLock.no_slow_jump
#print axioms YMGap.SpeedLock.speed_lock

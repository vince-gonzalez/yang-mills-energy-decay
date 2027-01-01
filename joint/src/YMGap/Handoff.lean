import YMGap.SpeedLock
import YMGap.Level
import YMGap.Sizes

/-! # Handing a box over to finer meshes

The bound for the jump gives a passing box at one fine mesh. If the box test number at a fixed physical size changes little when the mesh is made finer, the box passes at all finer meshes, with the same physical size. An error that is a power of the mesh is small enough. Then no sharp relation between the
coupling and the mesh is needed: the one-loop law of the existence theorem is enough. Neither the bound for the jump nor the comparison of meshes is proved here. -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Handoff

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- **The comparison of meshes.** At the same physical size `y ≥ 1`, the box test number at a finer mesh is at most the number at mesh `a`, plus `K a^κ y^q`. It is asked for infinitely many periods and, for each of them, infinitely many finer meshes. It is open. -/
def Comparison (run : Construction g) (K κ q : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ᶠ p in atTop, ∃ᶠ M in atTop, N ≤ M ∧ ∀ s t : ℕ, 256 ≤ s → 1 ≤ run.family.mesh N * s → run.family.mesh M * t = run.family.mesh N * s →
    Climb.num (PublicBridge.toUGroup g) (run.family.beta M p) t ≤ Climb.num (PublicBridge.toUGroup g) (run.family.beta N p) s + K * run.family.mesh N ^ κ * (run.family.mesh N * s) ^ q

/-- At one mesh: the climb, then a size that is 1000 times larger. -/
lemma passes {b₀ c β : ℝ} {R r : ℝ → ℝ} (h : SpeedLock.JumpBound g b₀ c R r) {L₀ L : ℕ} (hL₀ : 256 ≤ L₀) (pass : Climb.num (PublicBridge.toUGroup g) b₀ L₀ ≤ 0.058)
    (hb : b₀ ≤ β) (hβ : 0 < β) (hL : L₀ ≤ L) (hs : 100 * L₀ * ((1.7 + c) ^ 2 * Real.exp (R β - R b₀) + 1) ≤ L) :
    Climb.num (PublicBridge.toUGroup g) β (1000 * L) ≤ 0.008 := by
  have L256 : 256 ≤ L := hL₀.trans hL
  have nz : NeZero L := ⟨by omega⟩
  have t : Climb.num (PublicBridge.toUGroup g) β L ≤ 0.058 :=
    Scale.true_scale h.nonneg hb h.const (fun x hx _ => h.deriv x hx) (fun x hx _ => h.rate x hx) hL₀ pass hs (fun x hx _ hn => h.bound x hx L nz L256 hn)
  have u : Climb.num (PublicBridge.toUGroup g) β (1000 * L) ≤ 2 * Real.exp (-(((1000 * L : ℕ) : ℝ) / (100 * L))) := Level.larger hβ L256 t (by omega)
  refine u.trans ?_
  have l0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have e : ((1000 * L : ℕ) : ℝ) / (100 * L) = 10 := by push_cast; field_simp; norm_num
  rw [e, Real.exp_neg]
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have e2 : (1024 : ℝ) ≤ Real.exp 10 := by
    have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) e1 10
  have e3 : (Real.exp 10)⁻¹ ≤ (1024 : ℝ)⁻¹ := inv_anti₀ (by norm_num) e2
  norm_num at e3 ⊢
  linarith

/-- **The Handoff Theorem.** If the theory exists, the bound for the jump holds with a rate that is eventually at most `ρ`, and the comparison of meshes holds with `q (2 b ρ - 1) < κ`, then a box of bounded physical size passes the test. -/
theorem handoff {run : Construction g} (hR : run.Realizes B) {b₀ c x₁ ρ K κ q : ℝ} {R r : ℝ → ℝ} (h : SpeedLock.JumpBound g b₀ c R r) (hr : ∀ x, x₁ ≤ x → r x ≤ ρ)
    (K0 : 0 ≤ K) (q0 : 0 ≤ q) (hρ : 1 ≤ ρ * (2 * wilsonOneLoop B)) (hq : q * (ρ * (2 * wilsonOneLoop B) - 1) < κ) (k : Comparison run K κ q) : Clay.BoxInequality run := by
  obtain ⟨L₀, hL₀, pass⟩ := h.start
  obtain ⟨N₀, k⟩ := k
  have S := size hR (x₁ := max b₀ x₁) (c := c) (b₀ := b₀) L₀ hL₀ (fun x hx => h.deriv x ((le_max_left _ _).trans hx)) (fun x hx => hr x ((le_max_right _ _).trans hx)) hρ K0 q0 hq
  obtain ⟨N, ⟨L, hL, y1, hs, small⟩, hb, hβ, hN⟩ := (S.and ((SpeedLock.beta_large hR b₀).and ((SpeedLock.beta_large hR 1).and (eventually_ge_atTop N₀)))).exists
  refine ⟨run.family.mesh N * (1000 * L : ℕ), by linarith, (k N hN).mono fun p hp => hp.mono fun M ⟨hM, H⟩ => ?_⟩
  obtain ⟨t, t256, ht⟩ := finer hR hM (s := 1000 * L) (by omega)
  refine ⟨t, t256, ht.le, ?_⟩
  have a := passes h hL₀ pass (hb p) (by linarith [hβ p]) hL (hs p)
  have z : Climb.num (PublicBridge.toUGroup g) (run.family.beta M p) t ≤ 0.058 := by linarith [H (1000 * L) t (by omega) y1 ht]
  exact z

/-- **The expected rate.** If the rate tends to the one-loop rate `1/(2b)`, every power `κ > 0` is enough, with any growth `q` in the size. -/
theorem handoff_one_loop {run : Construction g} (hR : run.Realizes B) {b₀ c K κ q : ℝ} {R r : ℝ → ℝ} (h : SpeedLock.JumpBound g b₀ c R r)
    (lim : Tendsto r atTop (𝓝 (1 / (2 * wilsonOneLoop B)))) (K0 : 0 ≤ K) (q0 : 0 ≤ q) (k0 : 0 < κ) (k : Comparison run K κ q) : Clay.BoxInequality run := by
  have b := (SpeedLock.law hR).1
  have b2 : 0 < 2 * wilsonOneLoop B := by positivity
  set δ := κ / (q + 1) with hδ
  have d0 : 0 < δ := by positivity
  have e : (1 + δ) / (2 * wilsonOneLoop B) * (2 * wilsonOneLoop B) = 1 + δ := div_mul_cancel₀ _ b2.ne'
  have l : 1 / (2 * wilsonOneLoop B) < (1 + δ) / (2 * wilsonOneLoop B) := div_lt_div_of_pos_right (by linarith) b2
  obtain ⟨x₁, hx⟩ := eventually_atTop.1 (lim.eventually_lt_const l)
  refine handoff hR h (fun x hh => (hx x hh).le) K0 q0 (by rw [e]; linarith) ?_ k
  have : δ * (q + 1) = κ := div_mul_cancel₀ _ (by positivity)
  rw [e]; nlinarith

/-- **Existence, the bound for the jump and the comparison of meshes give the Clay problem.** None of them is proved here. -/
theorem clay_of_handoff (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g) (b₀ c K κ q : ℝ) (R r : ℝ → ℝ), run.Realizes B ∧
    SpeedLock.JumpBound g b₀ c R r ∧ Tendsto r atTop (𝓝 (1 / (2 * wilsonOneLoop B))) ∧ 0 ≤ K ∧ 0 ≤ q ∧ 0 < κ ∧ Comparison run K κ q) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, b₀, c, K, κ, q, R, r, hR, hj, lim, K0, q0, k0, k⟩ := h g hg
    exact ⟨B, run, hR, handoff_one_loop hR hj lim K0 q0 k0 k⟩

end YMGap.Handoff
end
#print axioms YMGap.Handoff.handoff
#print axioms YMGap.Handoff.handoff_one_loop
#print axioms YMGap.Handoff.clay_of_handoff

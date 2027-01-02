import YMGap.Steady
import YMGap.Reach
import YMGap.Handoff

/-! # Erosion and the Clay problem

One passing box at one mesh is enough, if the comparison of meshes holds from that mesh on with a small error (`one_box`). The length inequality gives such a box at every fine mesh, when its rate is eventually at most `ρ` with `q (2 b ρ - 1) < κ` (`erosion_box`). Neither the length inequality nor the
comparison of meshes is proved here. -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Erosion

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- At a size that is 1000 times larger the number is tiny. -/
lemma deep {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 256 ≤ L) (t : Climb.num (PublicBridge.toUGroup g) β L ≤ 0.058) :
    Climb.num (PublicBridge.toUGroup g) β (1000 * L) ≤ 0.008 := by
  have u : Climb.num (PublicBridge.toUGroup g) β (1000 * L) ≤ 2 * Real.exp (-(((1000 * L : ℕ) : ℝ) / (100 * L))) := Level.larger hβ hL t (by omega)
  refine u.trans ?_
  have l0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have e : ((1000 * L : ℕ) : ℝ) / (100 * L) = 10 := by push_cast; field_simp; norm_num
  rw [e, Real.exp_neg]
  have e2 : (1024 : ℝ) ≤ Real.exp 10 := by
    have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
  have e3 : (Real.exp 10)⁻¹ ≤ (1024 : ℝ)⁻¹ := inv_anti₀ (by norm_num) e2
  norm_num at e3 ⊢
  linarith

/-- The comparison of finer meshes with the one mesh `N`. -/
def ComparisonAt (run : Construction g) (N : ℕ) (K κ q : ℝ) : Prop :=
  ∃ᶠ p in atTop, ∃ᶠ M in atTop, N ≤ M ∧ ∀ s t : ℕ, 256 ≤ s → 1 ≤ run.family.mesh N * s → run.family.mesh M * t = run.family.mesh N * s →
    Climb.num (PublicBridge.toUGroup g) (run.family.beta M p) t ≤ Climb.num (PublicBridge.toUGroup g) (run.family.beta N p) s + K * run.family.mesh N ^ κ * (run.family.mesh N * s) ^ q

/-- **One box at one mesh.** If one size passes the test at one mesh, and the error of the comparison with that mesh is at most `0.05`, a box of bounded physical size passes at all the finer meshes. -/
theorem one_box {run : Construction g} (hR : run.Realizes B) {N L : ℕ} {K κ q : ℝ} (hL : 256 ≤ L) (y1 : 1 ≤ run.family.mesh N * (1000 * L : ℕ)) (hβ : ∀ p, 0 < run.family.beta N p)
    (pass : ∀ p, Climb.num (PublicBridge.toUGroup g) (run.family.beta N p) L ≤ 0.058) (small : K * run.family.mesh N ^ κ * (run.family.mesh N * (1000 * L : ℕ)) ^ q ≤ 0.05)
    (k : ComparisonAt run N K κ q) : Clay.BoxInequality run := by
  refine ⟨run.family.mesh N * (1000 * L : ℕ), by linarith, k.mono fun p hp => hp.mono fun M ⟨hM, H⟩ => ?_⟩
  obtain ⟨t, t256, ht⟩ := Handoff.finer hR hM (s := 1000 * L) (by omega)
  refine ⟨t, t256, ht.le, ?_⟩
  have z : Climb.num (PublicBridge.toUGroup g) (run.family.beta M p) t ≤ 0.058 := by linarith [H (1000 * L) t (by omega) y1 ht, deep (hβ p) hL (pass p)]
  exact z

/-- The length inequality from `b₀` on with rate `r = R'`, in the boxes whose number is at most `ε`, and a start at `b₀`. -/
structure Wear (g : GaugeGroup) (b₀ ε : ℝ) (R r : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ b₀
  pos : 0 < ε
  le : ε ≤ 0.1
  deriv : ∀ x, b₀ ≤ x → HasDerivAt R (r x) x
  rate : ∀ x, b₀ ≤ x → 0 ≤ r x
  start : ∃ L₀ : ℕ, 256 ≤ L₀ ∧ Climb.num (PublicBridge.toUGroup g) b₀ L₀ ≤ 0.058
  bound : ∀ b₁, LengthBound (PublicBridge.toUGroup g) b₀ b₁ ε r

/-- **Erosion and comparison give the box inequality.** -/
theorem erosion_box {run : Construction g} (hR : run.Realizes B) {b₀ ε x₁ ρ K κ q : ℝ} {R r : ℝ → ℝ} (h : Wear g b₀ ε R r) (hr : ∀ x, x₁ ≤ x → r x ≤ ρ)
    (K0 : 0 ≤ K) (q0 : 0 ≤ q) (hρ : 1 ≤ ρ * (2 * wilsonOneLoop B)) (hq : q * (ρ * (2 * wilsonOneLoop B) - 1) < κ) (k : Handoff.Comparison run K κ q) : Clay.BoxInequality run := by
  obtain ⟨L₀, hL₀, pass⟩ := h.start
  obtain ⟨N₀, k⟩ := k
  have S := size hR (half_pos h.pos) (x₁ := max b₀ x₁) (b₀ := b₀) L₀ hL₀ (fun x hx => h.deriv x ((le_max_left _ _).trans hx)) (fun x hx => hr x ((le_max_right _ _).trans hx)) hρ K0 q0 hq
  obtain ⟨N, ⟨m, n, m1, n1, y1, hs, small⟩, hb, hβ, hN⟩ := (S.and ((SpeedLock.beta_large hR b₀).and ((SpeedLock.beta_large hR 1).and (eventually_ge_atTop N₀)))).exists
  have big : 256 ≤ m * (L₀ * n) := hL₀.trans ((Nat.le_mul_of_pos_right _ n1).trans (Nat.le_mul_of_pos_left _ m1))
  exact one_box hR big y1 (fun p => by linarith [hβ p]) (fun p => (erosion h.pos h.nonneg (hb p) (fun x hx _ => h.deriv x hx) (fun x hx _ => h.rate x hx) hL₀ pass (h.bound _) n1 (hs p).1 (hs p).2).trans (by linarith [h.le])) small (k N hN)

/-- **Existence, the length inequality at the one-loop rate and the comparison of meshes give the Clay problem.** None of them is proved here. -/
theorem clay_of_erosion (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g) (b₀ ε K κ q : ℝ) (R r : ℝ → ℝ), run.Realizes B ∧
    Wear g b₀ ε R r ∧ Tendsto r atTop (𝓝 (1 / (2 * wilsonOneLoop B))) ∧ 0 ≤ K ∧ 0 ≤ q ∧ 0 < κ ∧ Handoff.Comparison run K κ q) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, b₀, ε, K, κ, q, R, r, hR, hw, lim, K0, q0, k0, k⟩ := h g hg
    have b := (SpeedLock.law hR).1
    have b2 : 0 < 2 * wilsonOneLoop B := by positivity
    set δ := κ / (q + 1) with hδ
    have d0 : 0 < δ := by positivity
    have e : (1 + δ) / (2 * wilsonOneLoop B) * (2 * wilsonOneLoop B) = 1 + δ := div_mul_cancel₀ _ b2.ne'
    have l : 1 / (2 * wilsonOneLoop B) < (1 + δ) / (2 * wilsonOneLoop B) := div_lt_div_of_pos_right (by linarith) b2
    obtain ⟨x₁, hx⟩ := eventually_atTop.1 (lim.eventually_lt_const l)
    refine ⟨B, run, hR, erosion_box hR hw (fun x hh => (hx x hh).le) K0 q0 (by rw [e]; linarith) ?_ k⟩
    have : δ * (q + 1) = κ := div_mul_cancel₀ _ (by positivity)
    rw [e]; nlinarith

end YMGap.Erosion
end
#print axioms YMGap.Erosion.one_box
#print axioms YMGap.Erosion.erosion_box
#print axioms YMGap.Erosion.clay_of_erosion

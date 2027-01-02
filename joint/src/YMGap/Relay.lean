import YMGap.ErosionClay
import YMGap.Levels

/-! # One refinement at a time

The comparison of meshes in `Handoff` is about all finer meshes. It follows from a comparison of each mesh with the next one only, because the errors form a geometric series (`relay`). And with matched levels in place of the length inequality the Clay problem needs no derivative in `β` (`clay_of_levels`). None of the hypotheses is proved here. -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Erosion

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- **One refinement.** For infinitely many periods, at every fine mesh `a` and every physical size `y ≥ 1`, the number at the next mesh is at most the number at mesh `a`, plus `K a^κ y^q`. It is open. -/
def OneStep (run : Construction g) (K κ q : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∃ᶠ p in atTop, ∀ M, N₀ ≤ M → ∀ s t : ℕ, 256 ≤ s → 1 ≤ run.family.mesh M * s → run.family.mesh (M + 1) * t = run.family.mesh M * s →
    Climb.num (PublicBridge.toUGroup g) (run.family.beta (M + 1) p) t ≤ Climb.num (PublicBridge.toUGroup g) (run.family.beta M p) s + K * run.family.mesh M ^ κ * (run.family.mesh M * s) ^ q

/-- The next mesh is at most half the mesh. -/
lemma halved {run : Construction g} (hR : run.Realizes B) (M : ℕ) : run.family.mesh (M + 1) ≤ run.family.mesh M / 2 := by
  obtain ⟨k, hk⟩ := hR.1.divides M
  have p0 := (run.family.denominator M).pos
  have lt : (run.family.denominator M).val < (run.family.denominator (M + 1)).val := run.family.denominatorStrict (Nat.lt_succ_self M)
  have k2 : 2 ≤ k := by
    by_contra hh
    have : k ≤ 1 := by omega
    have := Nat.mul_le_mul_left (run.family.denominator M).val this
    omega
  have a0 : (0 : ℝ) < (run.family.denominator M).val := by exact_mod_cast p0
  have k2' : (2 : ℝ) ≤ k := by exact_mod_cast k2
  simp only [WilsonFamily.mesh, hk]
  push_cast
  rw [mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) k2') (inv_nonneg.2 a0.le)

/-- **The Relay Theorem.** The comparison of each mesh with the next gives the comparison with all finer meshes, with the same powers. -/
theorem relay {run : Construction g} (hR : run.Realizes B) {K κ q : ℝ} (K0 : 0 ≤ K) (k0 : 0 < κ) (h : OneStep run K κ q) : Handoff.Comparison run (K / (1 - (1 / 2) ^ κ)) κ q := by
  obtain ⟨N₀, h⟩ := h
  have θ1 : (1 / 2 : ℝ) ^ κ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) k0
  have c0 : 0 < 1 - (1 / 2 : ℝ) ^ κ := by linarith
  refine ⟨N₀, fun N hN => h.mono fun p hp => (Filter.eventually_ge_atTop N).frequently.mono fun M hM => ⟨hM, fun s t hs y1 ht => ?_⟩⟩
  set y := run.family.mesh N * s with hy
  set C := K / (1 - (1 / 2 : ℝ) ^ κ) with hC
  have C0 : 0 ≤ C := div_nonneg K0 c0.le
  have CK : C * (1 - (1 / 2 : ℝ) ^ κ) = K := div_mul_cancel₀ _ c0.ne'
  have Y0 : 0 ≤ y ^ q := Real.rpow_nonneg (by linarith) _
  have key : ∀ M, N ≤ M → ∀ t : ℕ, run.family.mesh M * t = y →
      Climb.num (PublicBridge.toUGroup g) (run.family.beta M p) t ≤ Climb.num (PublicBridge.toUGroup g) (run.family.beta N p) s + C * (run.family.mesh N ^ κ - run.family.mesh M ^ κ) * y ^ q := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      intro t ht
      have a0 := SpeedLock.mesh_pos run N
      have e : t = s := by exact_mod_cast mul_left_cancel₀ a0.ne' (ht.trans hy)
      rw [e]; simp
    | succ M hM ih =>
      intro t ht
      obtain ⟨u, u256, hu⟩ := Handoff.finer hR hM hs
      have i := ih u hu
      have o := hp M (hN.trans hM) u t u256 (by rw [hu]; exact y1) (by rw [ht, hu])
      rw [hu] at o
      have a0 := SpeedLock.mesh_pos run M
      have half : run.family.mesh (M + 1) ^ κ ≤ (1 / 2) ^ κ * run.family.mesh M ^ κ := by
        rw [← Real.mul_rpow (by norm_num) a0.le]
        exact Real.rpow_le_rpow (SpeedLock.mesh_pos run (M + 1)).le (by linarith [halved hR M]) k0.le
      have j1 := mul_le_mul_of_nonneg_left half C0
      have j2 : K * run.family.mesh M ^ κ ≤ C * (run.family.mesh M ^ κ - run.family.mesh (M + 1) ^ κ) := by rw [← CK]; linarith only [j1]
      have j3 := mul_le_mul_of_nonneg_right j2 Y0
      linarith only [i, o, j3]
  have k := key M hM t ht
  have a0 : 0 ≤ run.family.mesh M ^ κ := Real.rpow_nonneg (SpeedLock.mesh_pos run M).le _
  have := mul_nonneg (mul_nonneg C0 a0) Y0
  linarith only [k, this]

/-- The matched levels from `b₀` on with rate `r = R'`, in boxes whose sides are at least `4096 exp (R b₁ - R b₀)`, and a start at `b₀`. In narrow boxes a wrapped flux string would be too light. -/
structure Rungs (g : GaugeGroup) (b₀ : ℝ) (R r : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ b₀
  deriv : ∀ x, b₀ ≤ x → HasDerivAt R (r x) x
  rate : ∀ x, b₀ ≤ x → 0 ≤ r x
  start : ∃ L₀ : ℕ, 256 ≤ L₀ ∧ Climb.num (PublicBridge.toUGroup g) b₀ L₀ ≤ 0.058
  bound : ∀ b₁, b₀ ≤ b₁ → ∀ V : ℕ, 4096 * Real.exp (R b₁ - R b₀) ≤ V → Matched (fun t => SylWilson.Zw (PublicBridge.toUGroup g) b₀ t V V V) (fun t => SylWilson.Zw (PublicBridge.toUGroup g) b₁ t V V V) (Real.exp (-(R b₁ - R b₀)))

/-- **Matched levels and comparison give the box inequality.** -/
theorem level_box {run : Construction g} (hR : run.Realizes B) {b₀ x₁ ρ K κ q : ℝ} {R r : ℝ → ℝ} (h : Rungs g b₀ R r) (hr : ∀ x, x₁ ≤ x → r x ≤ ρ)
    (K0 : 0 ≤ K) (q0 : 0 ≤ q) (hρ : 1 ≤ ρ * (2 * wilsonOneLoop B)) (hq : q * (ρ * (2 * wilsonOneLoop B) - 1) < κ) (k : Handoff.Comparison run K κ q) : Clay.BoxInequality run := by
  obtain ⟨L₀, hL₀, pass⟩ := h.start
  obtain ⟨N₀, k⟩ := k
  have S := size hR (show (0 : ℝ) < 0.058 by norm_num) (x₁ := max b₀ x₁) (b₀ := b₀) L₀ hL₀ (fun x hx => h.deriv x ((le_max_left _ _).trans hx)) (fun x hx => hr x ((le_max_right _ _).trans hx)) hρ K0 q0 hq
  obtain ⟨N, ⟨m, n, m1, n1, y1, hs, small⟩, hb, hβ, hN⟩ := (S.and ((SpeedLock.beta_large hR b₀).and ((SpeedLock.beta_large hR 1).and (eventually_ge_atTop N₀)))).exists
  have big : 256 ≤ m * (L₀ * n) := hL₀.trans ((Nat.le_mul_of_pos_right _ n1).trans (Nat.le_mul_of_pos_left _ m1))
  refine one_box hR big y1 (fun p => by linarith [hβ p]) (fun p => ?_) small (k N hN)
  have E0 := Real.exp_pos (-(R (run.family.beta N p) - R b₀))
  have EE : Real.exp (-(R (run.family.beta N p) - R b₀)) * Real.exp (R (run.family.beta N p) - R b₀) = 1 := by rw [← Real.exp_add]; simp
  have g0 : 0 ≤ R (run.family.beta N p) - R b₀ := sub_nonneg.2 (Scale.grows (fun x hx _ => h.deriv x hx) (fun x hx _ => h.rate x hx) le_rfl (hb p))
  have m2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith only [Real.one_le_exp g0, (hs p).1]
    exact_mod_cast this
  refine levels h.nonneg (h.nonneg.trans (hb p)) hL₀ pass m2 n1 E0.le ?_ (h.bound _ (hb p) _ ?_) (le_trans ?_ (hs p).2)
  · have := mul_le_mul_of_nonneg_left (hs p).1 E0.le
    linarith only [this, EE]
  · have l : (256 : ℝ) ≤ L₀ * n := by exact_mod_cast hL₀.trans (Nat.le_mul_of_pos_right _ n1)
    have := mul_le_mul (hs p).1 l (by norm_num) (Nat.cast_nonneg _)
    push_cast
    linarith only [this]
  · have p0 : 0 ≤ (m : ℝ) ^ 3 * Real.exp (-((n : ℝ) / 50)) := by positivity
    have := hβ p
    nlinarith only [p0, this]

/-- **Existence, matched levels at the one-loop rate and the comparison of each mesh with the next give the Clay problem.** None of them is proved here. -/
theorem clay_of_levels (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g) (b₀ x₁ ρ K κ q : ℝ) (R r : ℝ → ℝ), run.Realizes B ∧
    Rungs g b₀ R r ∧ (∀ x, x₁ ≤ x → r x ≤ ρ) ∧ 0 ≤ K ∧ 0 ≤ q ∧ 0 < κ ∧ 1 ≤ ρ * (2 * wilsonOneLoop B) ∧ q * (ρ * (2 * wilsonOneLoop B) - 1) < κ ∧ OneStep run K κ q) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, b₀, x₁, ρ, K, κ, q, R, r, hR, hw, hr, K0, q0, k0, hρ, hq, k⟩ := h g hg
    have c0 : 0 < 1 - (1 / 2 : ℝ) ^ κ := by linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) k0]
    exact ⟨B, run, hR, level_box hR hw hr (div_nonneg K0 c0.le) q0 hρ hq (relay hR K0 k0 k)⟩

end YMGap.Erosion
end
#print axioms YMGap.Erosion.relay
#print axioms YMGap.Erosion.level_box
#print axioms YMGap.Erosion.clay_of_levels

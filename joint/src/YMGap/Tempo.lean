import YangMills.Existence
import YMGap.Pace

/-! # The one-loop law and the lattice spacing

What `β / log (1/mesh) → 2 b` gives for `mesh * exp (R β)`, when the derivative of `R` is eventually below or above `1/(2b)` by a fixed amount. -/

set_option autoImplicit false
noncomputable section
open YangMills YangMills.Wilson
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.SpeedLock

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- The condition on the lattice spacing. -/
def Spacing (run : Construction g) (b₀ : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, ∃ᶠ p in atTop, ∃ᶠ N in atTop, b₀ ≤ run.family.beta N p ∧ run.family.mesh N ≤ K * Real.exp (-R (run.family.beta N p))

/-- `log (1/mesh)`. -/
def scale (run : Construction g) (N : ℕ) : ℝ := Real.log (run.family.mesh N)⁻¹

lemma mesh_pos (run : Construction g) (N : ℕ) : 0 < run.family.mesh N :=
  inv_pos.2 (Nat.cast_pos.2 (run.family.denominator N).pos)

lemma mesh_eq (run : Construction g) (N : ℕ) : run.family.mesh N = Real.exp (-scale run N) := by
  rw [scale, Real.log_inv, neg_neg, Real.exp_log (mesh_pos run N)]

lemma scale_top (run : Construction g) : Tendsto (scale run) atTop atTop := by
  have h : Tendsto (fun N => ((run.family.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp run.family.denominatorStrict.tendsto_atTop
  refine (Real.tendsto_log_atTop.comp h).congr fun N => ?_
  simp [scale, WilsonFamily.mesh]

/-- The one-loop law of the existence theorem, as two bounds. -/
lemma law {run : Construction g} (hR : run.Realizes B) : 0 < wilsonOneLoop B ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N in atTop, ∀ p, (2 * wilsonOneLoop B - ε) * scale run N ≤ run.family.beta N p ∧ run.family.beta N p ≤ (2 * wilsonOneLoop B + ε) * scale run N := by
  obtain ⟨_, lattice, _⟩ := hR
  refine ⟨lattice.positive, fun ε he => ?_⟩
  filter_upwards [lattice.running ε he, (scale_top run).eventually_gt_atTop 0] with N h hs p
  have h1 := abs_lt.1 (h p)
  have e : run.family.beta N p / scale run N * scale run N = run.family.beta N p := div_mul_cancel₀ _ hs.ne'
  change -ε < run.family.beta N p / scale run N - _ ∧ run.family.beta N p / scale run N - _ < ε at h1
  constructor <;> nlinarith [h1.1, h1.2]

lemma beta_large {run : Construction g} (hR : run.Realizes B) (x : ℝ) : ∀ᶠ N in atTop, ∀ p, x ≤ run.family.beta N p := by
  obtain ⟨b, h⟩ := law hR
  filter_upwards [h _ b, (scale_top run).eventually_ge_atTop (|x| / wilsonOneLoop B)] with N h hs p
  have := (div_le_iff₀ b).1 hs
  nlinarith [(h p).1, le_abs_self x]

/-- A slow rate: the spacing falls faster than `exp (-R β)` by any factor. -/
lemma slow {run : Construction g} (hR : run.Realizes B) {x₁ ρ : ℝ} {R r : ℝ → ℝ} (dR : ∀ x, x₁ ≤ x → HasDerivAt R (r x) x) (hr : ∀ x, x₁ ≤ x → r x ≤ ρ)
    (ρ0 : 0 ≤ ρ) (hρ : ρ * (2 * wilsonOneLoop B) < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ p, run.family.mesh N * Real.exp (R (run.family.beta N p)) ≤ δ := by
  obtain ⟨_, h⟩ := law hR
  set q := 1 - ρ * (2 * wilsonOneLoop B) with hq
  have q0 : 0 < q := by linarith
  set ε := q / (2 * (ρ + 1)) with hε
  have e0 : 0 < ε := by positivity
  have e1 : ρ * ε ≤ q / 2 := by
    have : ε * (2 * (ρ + 1)) = q := div_mul_cancel₀ _ (by positivity)
    nlinarith
  set D := R x₁ - ρ * x₁ with hD
  filter_upwards [h ε e0, beta_large hR x₁, (scale_top run).eventually_ge_atTop ((D - Real.log δ) * 2 / q)] with N h hx hs p
  have g1 : ρ * x₁ - R x₁ ≤ ρ * run.family.beta N p - R (run.family.beta N p) :=
    Scale.grows (b₀ := x₁) (R := fun x => ρ * x - R x) (r := fun x => ρ - r x)
      (fun x hx _ => (((hasDerivAt_id' x).const_mul ρ).fun_sub (dR x hx)).congr_deriv (by ring)) (fun x hx _ => sub_nonneg.2 (hr x hx)) le_rfl (hx p)
  have g2 := mul_le_mul_of_nonneg_left (h p).2 ρ0
  have g3 := (div_le_iff₀ q0).1 hs
  have s0 : 0 ≤ scale run N := by
    rw [scale]; apply Real.log_nonneg; simp only [WilsonFamily.mesh, inv_inv]; exact_mod_cast (run.family.denominator N).pos
  have g4 := mul_le_mul_of_nonneg_right e1 s0
  rw [mesh_eq, ← Real.exp_add, ← Real.le_log_iff_exp_le hδ]
  nlinarith

/-- **No fast rate.** If the rate is eventually at least `ρ > 1/(2b)`, the condition on the spacing is false. -/
theorem no_fast_spacing {run : Construction g} (hR : run.Realizes B) {b₀ x₁ ρ : ℝ} {R r : ℝ → ℝ} (dR : ∀ x, x₁ ≤ x → HasDerivAt R (r x) x)
    (hr : ∀ x, x₁ ≤ x → ρ ≤ r x) (hρ : 1 < ρ * (2 * wilsonOneLoop B)) : ¬ Spacing run b₀ R := by
  rintro ⟨K, often⟩
  obtain ⟨b, h⟩ := law hR
  have ρ0 : 0 < ρ := by by_contra hh; nlinarith
  set q := ρ * (2 * wilsonOneLoop B) - 1 with hq
  have q0 : 0 < q := by linarith
  set ε := q / (2 * ρ) with hε
  have e0 : 0 < ε := by positivity
  have e1 : ρ * ε = q / 2 := by rw [hε]; field_simp
  set D := R x₁ - ρ * x₁ with hD
  set K' := max K 1 with hK
  have K0 : 0 < K' := lt_max_of_lt_right one_pos
  have ev : ∀ᶠ N in atTop, ∀ p, ¬ (b₀ ≤ run.family.beta N p ∧ run.family.mesh N ≤ K * Real.exp (-R (run.family.beta N p))) := by
    filter_upwards [h ε e0, beta_large hR x₁, (scale_top run).eventually_gt_atTop ((Real.log K' - D) * 2 / q)] with N h hx hs p hh
    have g1 : R x₁ - ρ * x₁ ≤ R (run.family.beta N p) - ρ * run.family.beta N p :=
      Scale.grows (b₀ := x₁) (R := fun x => R x - ρ * x) (r := fun x => r x - ρ)
        (fun x hx _ => ((dR x hx).fun_sub ((hasDerivAt_id' x).const_mul ρ)).congr_deriv (by ring)) (fun x hx _ => sub_nonneg.2 (hr x hx)) le_rfl (hx p)
    have g2 := mul_le_mul_of_nonneg_left (h p).1 ρ0.le
    have g3 := (div_lt_iff₀ q0).1 hs
    have g4 : run.family.mesh N ≤ K' * Real.exp (-R (run.family.beta N p)) := hh.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    rw [mesh_eq, ← Real.exp_log K0, ← Real.exp_add, Real.exp_le_exp] at g4
    have e2 : ρ * ((2 * wilsonOneLoop B - ε) * scale run N) = scale run N + q / 2 * scale run N := by
      have : ρ * (2 * wilsonOneLoop B) = 1 + q := by rw [hq]; ring
      linear_combination scale run N * this - scale run N * e1
    nlinarith
  obtain ⟨p, hp⟩ := often.exists
  obtain ⟨N, h1, h2⟩ := (hp.and_eventually ev).exists
  exact h2 p h1

end YMGap.SpeedLock
end
#print axioms YMGap.SpeedLock.slow
#print axioms YMGap.SpeedLock.no_fast_spacing

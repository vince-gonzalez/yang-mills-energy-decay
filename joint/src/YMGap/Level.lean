import YMGap.Small

/-! # The level of the box test does not matter below 0.058

A box that passes at `0.058` makes all larger boxes pass, at a level that is exponentially small in the size. So the open inequality at the level
`0.058` and at any smaller positive level are the same statement, and for each period and mesh passing is settled once and for all at larger sizes.
The step from one box to larger boxes is SYLforge's theorem, in José Cláudio da Silva Junior's formal proof. -/

noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Level

variable {g : GaugeGroup}

/-- The box number. -/
def number (g : GaugeGroup) (β : ℝ) (L : ℕ) : ℝ := E8.seed0 (SeedPublic.Fw g β) L

/-- The open inequality with the level `δ`. At `0.058` it is `Clay.BoxInequality`. -/
def BoxAt (run : Construction g) (δ : ℝ) : Prop :=
  ∃ ell : ℝ, 0 < ell ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    ∃ L : ℕ, 256 ≤ L ∧ run.family.mesh N * L ≤ ell ∧ number g (run.family.beta N p) L ≤ δ

lemma boxAt_iff (run : Construction g) : BoxAt run 0.058 ↔ Clay.BoxInequality run := Iff.rfl

/-- **Once a box passes, every larger box passes, and better.** -/
theorem larger {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 256 ≤ L) (h : number g β L ≤ 0.058) {S : ℕ} (hS : L ≤ S) :
    number g β S ≤ 2 * Real.exp (-((S : ℝ) / (100 * L))) :=
  (SylWilson.sylPurity g β hβ L hL (Join.seedAt_of_box hβ h) S hS).1

/-- A size factor that depends on the level only. -/
lemma factor {δ : ℝ} (hδ : 0 < δ) : ∃ k : ℕ, 1 ≤ k ∧ 2 * Real.exp (-((k : ℝ) / 100)) ≤ δ := by
  obtain ⟨k, hk⟩ := exists_nat_ge (100 * Real.log (2 / δ))
  refine ⟨k + 1, by omega, ?_⟩
  have h1 : Real.log (2 / δ) ≤ ((k + 1 : ℕ) : ℝ) / 100 := by push_cast; linarith
  have h2 : Real.exp (-(((k + 1 : ℕ) : ℝ) / 100)) ≤ δ / 2 := by
    rw [show δ / 2 = Real.exp (-Real.log (2 / δ)) by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]]
    exact Real.exp_le_exp.2 (by linarith)
  linarith

/-- **All levels below `0.058` are the same open inequality.** -/
theorem level_free {B : Maxwell.Reference g} {run : Construction g} (hR : run.Realizes B) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 0.058) :
    BoxAt run δ ↔ Clay.BoxInequality run := by
  constructor
  · rintro ⟨ell, hl, h⟩
    exact ⟨ell, hl, h.mono fun p hp => hp.mono fun N ⟨L, a, b, c⟩ => ⟨L, a, b, c.trans h1⟩⟩
  · rintro ⟨ell, hl, h⟩
    obtain ⟨k, hk, hkδ⟩ := factor h0
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    refine ⟨k * ell, by positivity, h.mono fun p hp => hp.mono fun N ⟨L, a, b, c⟩ => ⟨k * L, by nlinarith, ?_, ?_⟩⟩
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left b hk0.le]
    · have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      refine (larger (SeedPublic.beta_pos hR.1 N p) a c (S := k * L) (by nlinarith)).trans ?_
      rwa [show ((k * L : ℕ) : ℝ) / (100 * L) = (k : ℝ) / 100 by push_cast; field_simp]

/-- **If the inequality fails, it fails at every size.** At all large periods and fine meshes, every box up to any given size stays above the level. -/
theorem fails_everywhere {run : Construction g} (h : ¬ Clay.BoxInequality run) (ell : ℝ) (hl : 0 < ell) :
    ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ L : ℕ, 256 ≤ L → run.family.mesh N * L ≤ ell → 0.058 < number g (run.family.beta N p) L := by
  by_contra hh
  refine h ⟨ell, hl, ?_⟩
  refine (not_eventually.1 hh).mono fun p hp => (not_eventually.1 hp).mono fun N hN => ?_
  push Not at hN
  exact hN

/-- **The passing size.** In every theory of the construction there is a length `a > 0` below which all boxes fail at all large periods and fine meshes.
If the inequality holds there is also a length `b` such that, at infinitely many periods and meshes, all boxes of size at least `b` pass. -/
theorem passing_size {B : Maxwell.Reference g} {run : Construction g} (hR : run.Realizes B) :
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ L : ℕ, 256 ≤ L → run.family.mesh N * L ≤ a →
      0.058 < number g (run.family.beta N p) L) ∧
    (Clay.BoxInequality run → ∃ b : ℝ, 0 < b ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∀ S : ℕ, b ≤ run.family.mesh N * S →
      number g (run.family.beta N p) S ≤ 0.058) := by
  constructor
  · obtain ⟨a, ha, h⟩ := Small.small_boxes_fail hR
    exact ⟨a, ha, h.mono fun p hp => hp.mono fun N hN L h1 h2 => not_le.1 (hN L h1 h2)⟩
  · rintro ⟨ell, hl, h⟩
    obtain ⟨k, hk, hkδ⟩ := factor (show (0 : ℝ) < 0.058 by norm_num)
    have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨k * ell, by positivity, h.mono fun p hp => hp.mono fun N ⟨L, a, b, c⟩ S hS => ?_⟩
    have hm : 0 < run.family.mesh N := by unfold WilsonFamily.mesh; exact inv_pos.2 (by exact_mod_cast (run.family.denominator N).pos)
    have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have h3 : (k : ℝ) * L ≤ S := by
      refine le_of_mul_le_mul_left ?_ hm
      nlinarith [mul_le_mul_of_nonneg_left b (by linarith : (0 : ℝ) ≤ k)]
    have h4 : L ≤ S := by
      have : (L : ℝ) ≤ S := by nlinarith
      exact_mod_cast this
    refine (larger (SeedPublic.beta_pos hR.1 N p) a c h4).trans (le_trans ?_ hkδ)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith

end YMGap.Level
end
#print axioms YMGap.Level.level_free
#print axioms YMGap.Level.fails_everywhere
#print axioms YMGap.Level.passing_size

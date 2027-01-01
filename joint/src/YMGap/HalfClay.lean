import YMGap.Half
import YMGap.Level

/-! # The gap condition and the Clay problem

One spatial box, a gap for its transfer matrix in physical units, and a bound on the box number at half the time give the box inequality, and with it
the Clay problem. -/

noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter Syl
open scoped Topology

namespace YMGap.Half

variable {g : GaugeGroup}

/-- The partition function with time `t` and side `4n` in space. -/
def column (g : GaugeGroup) (β : ℝ) (n t : ℕ) : ℝ := SylWilson.Zw (PublicBridge.toUGroup g) β t (4 * n) (4 * n) (4 * n)

lemma column_spec (g : GaugeGroup) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) : Spec (column g β n) :=
  (SylWilson.symSpec (PublicBridge.toUGroup g) hβ).spec _ _ _ (by omega) (by omega) (by omega)

lemma number_column (g : GaugeGroup) (β : ℝ) (n : ℕ) : Level.number g β (2 * n) = Af (column g β n) (2 * n) := by
  have : Level.number g β (2 * n) = A4 (SylWilson.Zw (PublicBridge.toUGroup g) β) (2 * n) (2 * (2 * n)) (2 * (2 * n)) (2 * (2 * n)) := rfl
  rw [this, show 2 * (2 * n) = 4 * n by ring]; rfl

/-- **The gap condition.** At infinitely many periods and meshes there is a spatial box of bounded physical size whose transfer matrix has a gap `κ` in physical units,
and the number at a quarter of its side in time, plus 4, is at most the gap times this time. Open at weak coupling. -/
def GapCondition (run : Construction g) : Prop :=
  ∃ ell κ : ℝ, 0 < ell ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ n : ℕ, 128 ≤ n ∧ run.family.mesh N * (2 * n : ℕ) ≤ ell ∧
    Gap (column g (run.family.beta N p) n) (κ * run.family.mesh N) ∧
    Af (column g (run.family.beta N p) n) n + 4 ≤ κ * run.family.mesh N * n

theorem box_of_gap {B : Maxwell.Reference g} {run : Construction g} (hR : run.Realizes B) (h : GapCondition run) : Clay.BoxInequality run := by
  obtain ⟨ell, κ, hl, h⟩ := h
  refine ⟨ell, hl, h.mono fun p hp => hp.mono fun N ⟨n, h1, h2, h3, h4⟩ => ⟨2 * n, by omega, h2, ?_⟩⟩
  change Level.number g _ (2 * n) ≤ 0.058
  rw [number_column]
  exact passes (column_spec g (SeedPublic.beta_pos hR.1 N p).le (by omega)) h3 (by omega) h4

/-- **Existence and the gap condition give the Clay problem.** Neither is proved here. -/
theorem clay_of_gap (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧ GapCondition run) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, hR, hc⟩ := h g hg
    exact ⟨B, run, hR, box_of_gap hR hc⟩

end YMGap.Half
end
#print axioms YMGap.Half.clay_of_gap

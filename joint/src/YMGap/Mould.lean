import YMGap.Tally
import YMGap.Template

/-! # The Tally Theorem with block steps

The weights in the Tally Theorem can be taken from block steps. Then each of its conditions is about one explicit function: the change of the effective action on the lattice of unit side, in the half box and in the full box, between a mesh and the next one. What remains open is the size of its mean, and one passing box. -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology
open YangMillsMassGap.G5A (UGroup)
open YMGap.Template

namespace YMGap.Erosion

/-- The sides of the half box. -/
abbrev halfSides (Y : ℕ) : Fin 4 → ℕ := ![Y, 2 * Y, 2 * Y, 2 * Y]
/-- The sides of the full box. -/
abbrev fullSides (Y : ℕ) : Fin 4 → ℕ := ![2 * Y, 2 * Y, 2 * Y, 2 * Y]

instance half_ne (Y : ℕ) [h : NeZero Y] : ∀ μ, NeZero (halfSides Y μ) := fun μ => ⟨by have := h.ne; fin_cases μ <;> simp [halfSides] <;> omega⟩
instance full_ne (Y : ℕ) [h : NeZero Y] : ∀ μ, NeZero (fullSides Y μ) := fun μ => ⟨by have := h.ne; fin_cases μ <;> simp [fullSides] <;> omega⟩

/-- The mean change of the effective action per cell is at most `c + η` in the half box under the new weight, and at least `c - η` in the full box under the old one. Both boxes use the same rules. -/
def MeanChange {d : ℕ} (G : UGroup d) (β β' : ℝ) (rs rs' : List (Rule G)) (Y : ℕ) [NeZero Y] (η : ℝ) : Prop :=
  ∃ c : ℝ,
    Averages.mean (G5B.haarConfigG G (Site := R5.QTorus (halfSides Y))) (action β' rs' (halfSides Y)) (fun V => action β' rs' (halfSides Y) V - action β rs (halfSides Y) V) ≤ (c + η) * (8 * (Y : ℝ) ^ 4) ∧
    (c - η) * (2 * (8 * (Y : ℝ) ^ 4)) ≤ Averages.mean (G5B.haarConfigG G (Site := R5.QTorus (fullSides Y))) (action β rs (fullSides Y)) fun V => action β' rs' (fullSides Y) V - action β rs (fullSides Y) V

/-- **Block steps give the weights**, in the half box and in the full box. -/
theorem refined_of_blocks {d : ℕ} {G : UGroup d} {β β' : ℝ} {rs rs' : List (Rule G)} {Y : ℕ} [NeZero Y] {η : ℝ} (h : MeanChange G β β' rs rs' Y η) :
    Refined G β β' (Y * sides rs) (Y * sides rs') η (8 * (Y : ℝ) ^ 4) := by
  obtain ⟨c, a, b⟩ := h
  have eh : ∀ k : ℕ, (fun μ => halfSides Y μ * k) = ![Y * k, 2 * (Y * k), 2 * (Y * k), 2 * (Y * k)] := fun k => by
    funext μ; fin_cases μ <;> simp [halfSides, mul_assoc]
  have ef : ∀ k : ℕ, (fun μ => fullSides Y μ * k) = ![2 * (Y * k), 2 * (Y * k), 2 * (Y * k), 2 * (Y * k)] := fun k => by
    funext μ; fin_cases μ <;> simp [fullSides, mul_assoc]
  have wh := weights (G := G) β β' rs rs' (halfSides Y)
  have wf := weights (G := G) β β' rs rs' (fullSides Y)
  rw [eh, eh] at wh
  rw [ef, ef] at wf
  exact ⟨_, _, _, _, _, _, _, _, _, _, c, wh, wf, a, b⟩

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- The conditions of the Tally Theorem for block steps. The box has the whole number `Y` as its physical size. At each mesh the rules have the total block side `1/a_M`, so they end on the lattice of unit side. It is open. -/
structure Moulded (run : Construction g) (N Y : ℕ) [NeZero Y] (η : ℕ → ℝ) : Prop where
  size : 256 ≤ Y * (run.family.denominator N).val
  nonneg : ∀ M, 0 ≤ η M
  sum : Summable η
  small : 32 * (Y : ℝ) ^ 4 * ∑' k, η (N + k) ≤ 0.05
  periods : ∃ᶠ p in atTop, Climb.num (PublicBridge.toUGroup g) (run.family.beta N p) (Y * (run.family.denominator N).val) ≤ 0.008 ∧
    ∀ M, N ≤ M → ∃ rs rs' : List (Rule (PublicBridge.toUGroup g)), sides rs = (run.family.denominator M).val ∧ sides rs' = (run.family.denominator (M + 1)).val ∧
      MeanChange (PublicBridge.toUGroup g) (run.family.beta M p) (run.family.beta (M + 1) p) rs rs' Y (η M)

theorem moulded {run : Construction g} {N Y : ℕ} [NeZero Y] {η : ℕ → ℝ} (h : Moulded run N Y η) : Tallied run N (Y * (run.family.denominator N).val) η := by
  have d0 : ∀ M, ((run.family.denominator M).val : ℝ) ≠ 0 := fun M => by exact_mod_cast (run.family.denominator M).pos.ne'
  have unit : ∀ M (s : ℕ), run.family.mesh M * s = Y → s = Y * (run.family.denominator M).val := fun M s hs => by
    have e : ((run.family.denominator M).val : ℝ)⁻¹ * s = Y := hs
    have e' : (s : ℝ) = Y * (run.family.denominator M).val := by rw [← e]; field_simp [d0 M]
    exact_mod_cast e'
  have y : run.family.mesh N * ((Y * (run.family.denominator N).val : ℕ) : ℝ) = Y := by
    show ((run.family.denominator N).val : ℝ)⁻¹ * _ = _
    push_cast
    field_simp [d0 N]
  refine ⟨h.size, h.nonneg, h.sum, by rw [y]; exact h.small, h.periods.mono fun p ⟨pass, hp⟩ => ⟨pass, fun M hM s t hs ht => ?_⟩⟩
  obtain ⟨rs, rs', e, e', k⟩ := hp M hM
  rw [y] at hs ⊢
  have r := refined_of_blocks k
  rw [e, e', ← unit M s hs, ← unit (M + 1) t (ht.trans hs)] at r
  exact r

/-- **Existence, one passing box at one mesh, and block rules whose mean changes have a small sum give the Clay problem.** None of them is proved here. -/
theorem clay_of_mould (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g) (N Y : ℕ) (_ : NeZero Y) (η : ℕ → ℝ), run.Realizes B ∧ Moulded run N Y η) :
    Clay.YangMillsExistenceAndMassGap :=
  clay_of_tally fun g hg => by
    obtain ⟨B, run, N, Y, _, η, hR, t⟩ := h g hg
    exact ⟨B, run, N, _, η, hR, moulded t⟩

end YMGap.Erosion
end
#print axioms YMGap.Erosion.refined_of_blocks
#print axioms YMGap.Erosion.moulded
#print axioms YMGap.Erosion.clay_of_mould

import Mathlib
import YangMills.VacuumReconstruction
import YangMills.StressTensor
import YangMills.FreeFields

/-! OpenAI's definitions, from their own files. -/

namespace OpenAI

-- ===== our names for two of their notions
noncomputable section
open YangMills MeasureTheory Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff

/-- A window equals one near the first marked field and has compact smooth
support away from the spectator insertion points. -/
def TranslationWindow {n : ℕ} (x : Points (n + 1)) (χ : Spacetime → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 (x 0)] (fun _ => 1) ∧
    ∀ i : Fin n, x i.succ ∉ tsupport χ

/-- Correlation with a component of the stress tensor at a new first point. -/
def stressCorrelation {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (phase : Option T.Character) (stress : Axis → Axis → T.Field 4)
    {n : ℕ} (fields : Fin (n + 1) → T.Tag) (x : Points (n + 1))
    (a b : Axis) (y : Spacetime) : ℂ :=
  T.correlation phase (Fin.cons ⟨4, stress a b⟩ fields)
    (WithLp.toLp 2 (Fin.cons y x.ofLp))

end

end OpenAI

noncomputable section
open YangMills
theorem YangMills.Hierarchy.Reconstructed.wightman {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (h : T.Reconstructed) : T.theory.Axioms := h.axioms
end

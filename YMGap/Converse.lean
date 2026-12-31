import YMGap.Definitions
import YMGap.Support
import YMGap.MeanZero
import YMGap.WardDecay
import YMGap.StressGap
import YMGap.FromStress
import YMGap.StressDecay

/-! # The converse: a mass gap makes the stress-stress functions decay exponentially -/

noncomputable section
open OpenAI YangMills
open MeasureTheory Filter Set Function
open scoped Topology ContDiff

namespace YMGap
open YMGap.MeanZero
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

lemma polyLabels (P : Reconstruction.Phases T) : YMGap.Support.PolyLabels T.theory := fun l =>
  ⟨1, fun _ => 1, fun _ => l, fun a => by rw [translations_fix T P]; simp [YMGap.Support.ev]⟩

/-- **A mass gap gives exponential decay of the stress-stress functions.** -/
theorem stress_decay_of_mass_gap (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws)
    (P : Reconstruction.Phases T)
    (hgap : ∃ gap : ℝ, 0 < gap ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ (m : ℂ) (A : ℝ) (K : ℕ), ∀ x : Points 2,
      time (x 0) = 0 → 1 ≤ time (x 1) →
        ‖T.correlation (some T.selected) ![⟨4, T.stress a b⟩, ⟨4, T.stress a b⟩] x - m‖ ≤
          A * (1 + ‖x‖) ^ K * Real.exp (-(κ * time (x 1))) := by
  obtain ⟨c, hc, hg0⟩ := hgap
  have hgr := growth T P
  have hw : ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) T.stress f x a b y) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) T.stress f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)) :=
    fun n f x hx χ hχ b => ward T hU W n f x hx χ hχ b
  have hk : ∃ k : ℕ, ∀ (a b : Axis) f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel 4 (T.stress a b)) f T.theory.fields.vacuum).1 = 0 := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    exact ⟨k, fun a b f => YMGap.WardDecay.gap_mono _ hk.le (by rw [hg0]; rfl)⟩
  obtain ⟨s, m, hs, hm, -⟩ := YMGap.StressGap.mean_zero hU hgr hL.unitOperator hw hk
  obtain ⟨G, hG⟩ := exT hU
  refine ⟨c / 2, half_pos hc, fun a b => ?_⟩
  let S : T.Tag := ⟨4, T.stress a b⟩
  let S' : T.Tag := ⟨4, s a b⟩
  let v : Fin 2 → T.Tag := Fin.cons S' ![S]
  obtain ⟨A, K, hA, h⟩ := dec T.theory hU.axioms (polyLabels T P) (n := 1) (lb T ∘ v) hc
    (fun f => hm a b f) (fun f => by rw [hg0]; rfl) (hG.2.1 2 (lb T ∘ v)).continuousOn (hG.1 2 (lb T ∘ v))
    (hG.2.2.1 2 (lb T ∘ v)) (hG.2.2.2 2 (lb T ∘ v))
  refine ⟨m a b * cone T S 0, A * 2 ^ K, K, fun x h0 h1 => ?_⟩
  have hx : x ∈ WilsonFamily.separated 2 := by
    change Function.Injective x.ofLp
    have hne : x 0 ≠ x 1 := fun he => by rw [← he, h0] at h1; norm_num at h1
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  -- the constant part splits off
  obtain ⟨L, hLin⟩ := hL.linearInsertion (some T.selected) x hx ![S]
  have e0 : T.correlation (some T.selected) (Fin.cons ⟨4, T.unitAtFour⟩ ![S]) x = cone T S 0 := by
    rw [hL.unitInsertion (some T.selected) x hx ![S], ← YMGap.StressGap.means_const hU hgr hL.unitOperator hw hk S (x 1) 0]
    unfold cone
    congr 1
    · funext i; rw [Subsingleton.elim i 0]; rfl
    · apply (WithLp.equiv 2 _).injective
      funext i; rw [Subsingleton.elim i 0]; rfl
  have e1 : T.correlation (some T.selected) ![S, S] x - m a b * cone T S 0 = T.correlation (some T.selected) v x := by
    have h2 := hLin (s a b)
    rw [hs, map_sub, map_smul, hLin, hLin, e0, smul_eq_mul] at h2
    rw [← hs] at h2
    exact h2
  -- the centered part is a value of the continuation
  let p := tx 2 x
  have hpt : ∀ i, p.1 i = time (x i) := fun i => rfl
  have hps : ∀ i, p.2 i = spatial (x i) := fun i => rfl
  have hp : StrictMono p.1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · change time (x 0) < time (x 1); linarith
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have e2 : T.correlation (some T.selected) v x = G 2 (lb T ∘ v) (fun i => p.1 i * Complex.I) p.2 := by
    have := corr_eq T hU hgr hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 v (p := p) hp
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  have hn : ∀ i, |time (x i)| ≤ ‖x‖ ∧ ‖spatial (x i)‖ ≤ ‖x‖ := fun i => by
    have h3 := st_norm (x i)
    have h4 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    exact ⟨(abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖spatial (x i)‖]) (norm_nonneg _)).trans h4 |> fun h => h,
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by nlinarith [sq_nonneg (time (x i))]) |>.trans h4⟩
  have h5 := h p.1 1 ⟨one_pos, le_rfl⟩ (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · change 1 ≤ time (x 1) - time (x 0); linarith
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)) p.2 (time (x 1)) (fun i => by
      rw [Subsingleton.elim i 0]; change time (x 1) ≤ time (x 1) - time (x 0); linarith)
  rw [e1, e2]
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have h6 : ‖p.1‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (hn i).1
  have h7 : ‖p.2‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (hn i).2
  rw [mul_assoc, ← mul_pow, div_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x]) K) hA

/-- **OpenAI's theory has a mass gap exactly when its stress-stress functions decay exponentially.** -/
theorem mass_gap_iff_stress_decay (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws)
    (P : Reconstruction.Phases T) :
    (∃ gap : ℝ, 0 < gap ∧ T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0) ↔
    ∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ (m : ℂ) (A : ℝ) (K : ℕ), ∀ x : Points 2,
      time (x 0) = 0 → 1 ≤ time (x 1) →
        ‖T.correlation (some T.selected) ![⟨4, T.stress a b⟩, ⟨4, T.stress a b⟩] x - m‖ ≤
          A * (1 + ‖x‖) ^ K * Real.exp (-(κ * time (x 1))) :=
  ⟨stress_decay_of_mass_gap T hU hL W P, mass_gap_of_stress_decay T hU hL W P⟩

end YMGap
end

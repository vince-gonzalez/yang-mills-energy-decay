import YMGap.Definitions
import YMGap.Energy

/-! # The mass is finite

The theory has states of finite positive energy. Otherwise every state is a multiple of the vacuum, and then the
centered trace of the stress tensor has no two-point function, against its short-distance behaviour. -/

noncomputable section
open OpenAI YangMills
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace YMGap
open YMGap.MeanZero

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- **There is energy between zero and some finite number.** -/
theorem mass_finite (hU : T.Reconstructed) (hL : T.TraceTest) (P : Reconstruction.Phases T) :
    ∃ M : ℝ, 0 < M ∧ T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < M} ≠ 0 := by
  by_contra hh
  push Not at hh
  have hT := hU.axioms
  have ht : Measurable (time : Spacetime → ℝ) := by unfold time; fun_prop
  -- every state has energy zero, so momentum zero
  have hz : ∀ v : T.H.carrier, ∀ᵐ p ∂(T.theory.energyMomentum.diagonal v), p = 0 := fun v => by
    haveI := T.theory.energyMomentum.finite v
    have h1 : ∀ k : ℕ, ∀ᵐ p ∂(T.theory.energyMomentum.diagonal v), ¬ (0 < time p ∧ time p < (k : ℝ) + 1) := fun k => by
      have hS : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < (k : ℝ) + 1} :=
        (measurableSet_lt measurable_const ht).inter (measurableSet_lt ht measurable_const)
      have h2 := T.theory.energyMomentum.diagonalIdentity hS v
      rw [hh _ (by positivity)] at h2
      have h3 : (T.theory.energyMomentum.diagonal v).real {p : Spacetime | 0 < time p ∧ time p < (k : ℝ) + 1} = 0 := by
        have : (((T.theory.energyMomentum.diagonal v).real {p : Spacetime | 0 < time p ∧ time p < (k : ℝ) + 1} : ℝ) : ℂ) = 0 := by
          rw [h2]; simp
        exact_mod_cast this
      exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h3)
    filter_upwards [ae_all_iff.2 h1, ae_cone T.theory hT v] with p hp hc
    have hc' : ‖spatial p‖ ≤ time p := hc
    have t0 : time p = 0 := by
      by_contra hne
      have hpos : 0 < time p := lt_of_le_of_ne ((norm_nonneg _).trans hc') (Ne.symm hne)
      obtain ⟨k, hk⟩ := exists_nat_gt (time p)
      exact hp k ⟨hpos, by linarith⟩
    have s0 : spatial p = 0 := norm_le_zero_iff.1 (t0 ▸ hc')
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact t0
    · exact congrFun (congrArg (fun q : Space => q.ofLp) s0) j
  -- so the centered trace kills the vacuum
  let a : T.Tag := ⟨4, T.centeredTrace⟩
  have hv : ∀ f, (T.theory.fields.field (lb T a) f T.theory.fields.vacuum).1 = 0 := fun f =>
    vec_eq_vac T.theory hT (hz _) (hL.centered f)
  have hvev : ∀ tests : Fin 2 → YangMills.TestFunction, T.theory.fields.vacuumExpectation (lb T ∘ fun _ : Fin 2 => a) tests = 0 := fun tests => by
    unfold FieldSystem.vacuumExpectation
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    change inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (lb T a) (tests 0)
      (T.theory.fields.field (lb T a) (tests 1) T.theory.fields.vacuum)).1 = _
    have e : T.theory.fields.field (lb T a) (tests 1) T.theory.fields.vacuum = 0 := Subtype.ext (hv _)
    rw [e, map_zero]; simp
  -- and its two-point function is zero
  obtain ⟨G, hG⟩ := exT hU
  have hzero : ∀ r : ℝ, 0 < r → T.traceTwo r = 0 := fun r hr => by
    let p := tx 2 (Hierarchy.timePair r)
    have hp0 : p.1 0 = -(r / 2) := by
      change time ((Hierarchy.timePair r).ofLp 0) = _
      simp [Hierarchy.timePair, time, timeAxis, Fin.snoc, Fin.append, Fin.addCases, Fin.last]
    have hp1 : p.1 1 = r / 2 := by
      change time ((Hierarchy.timePair r).ofLp 1) = _
      simp [Hierarchy.timePair, time, timeAxis, Fin.snoc, Fin.append, Fin.addCases, Fin.last]
    have hp : StrictMono p.1 := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      rw [Subsingleton.elim i 0]
      change p.1 0 < p.1 1
      rw [hp0, hp1]; linarith
    have h1 := corr_eq T hU (growth T P) hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 (fun _ : Fin 2 => a) hp
    rw [ContinuousLinearEquiv.symm_apply_apply] at h1
    unfold Hierarchy.traceTwo
    rw [h1]
    refine uniq2 (D' := fun _ _ => 0) (v := fun _ => 0) (hG.2.1 2 _).continuousOn continuousOn_const (hG.1 2 _)
      (fun _ => differentiableOn_const _) (hG.2.2.1 2 _) ⟨0, 0, fun z δ hδ hz X => by simp⟩ (fun height hh tests => ?_)
      (fun height hh tests => by simp) ?_ _
    · have := hG.2.2.2 2 (lb T ∘ fun _ : Fin 2 => a) height hh tests
      rwa [hvev] at this
    · intro i j hij
      simpa using hp hij
  have h2 : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hzero r hr, smul_zero])
  have h3 := tendsto_nhds_unique hL.shortDistance h2
  have h4 := hL.amplitudePositive
  have h5 : 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 = 0 := by exact_mod_cast h3
  linarith

/-- **With the decay, the mass exists: it is positive and finite.** -/
theorem mass_of_energy_decay (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws) (P : Reconstruction.Phases T)
    (hdec : ∃ (κ : ℝ) (m : ℂ) (B : ℝ), 0 < κ ∧ ∀ τ : ℝ, 1 ≤ τ →
      ‖T.correlation (some T.selected) ![energy T, energy T] (onLine τ) - m‖ ≤ B * Real.exp (-(κ * τ))) :
    ∃ gap M : ℝ, 0 < gap ∧ gap < M ∧ T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0 ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < M} ≠ 0 := by
  obtain ⟨gap, hg, h1⟩ := mass_gap_of_energy_decay T hU hL W P hdec
  obtain ⟨M, hM, h2⟩ := mass_finite T hU hL P
  refine ⟨gap, M, hg, ?_, h1, h2⟩
  by_contra hle
  push Not at hle
  refine h2 (ContinuousLinearMap.ext fun v => ?_)
  exact proj_mono T.theory hle (by rw [h1]; rfl)

end YMGap
end

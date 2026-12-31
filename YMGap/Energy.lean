import YMGap.Definitions
import YMGap.Labels
import YMGap.MeanZero
import YMGap.DimGap
import YMGap.StressGap
import YMGap.FromStress
import YMGap.Converse
import YMGap.Line

/-! # The mass gap from the energy density on one line

The stress tensor is spanned by the Lorentz boosts of the energy density, and a gap survives boosts.
With `ray_gap` the whole mass gap comes down to one function of one number: the correlation of the
energy density with itself at two points which differ only in Euclidean time. -/

noncomputable section
open OpenAI YangMills
open MeasureTheory Filter Set Function
open scoped Topology ContDiff InnerProductSpace

namespace YMGap

section Boost
open YMGap.MeanZero
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma vac_band (hT : T.Axioms) (c : ℝ) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < c} T.fields.vacuum.1 = 0 := by
  have ht : Measurable (time : Spacetime → ℝ) := by unfold time; fun_prop
  have hS : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < c} :=
    (measurableSet_lt measurable_const ht).inter (measurableSet_lt ht measurable_const)
  have hS0 : (0 : Spacetime) ∈ {p : Spacetime | 0 < time p ∧ time p < c}ᶜ := fun h => by
    have h1 : (0 : ℝ) < time 0 := h.1
    simp [time] at h1
  have h1 := projection_vac T hT hS.compl hS0
  have h2 := DFunLike.congr_fun (T.energyMomentum.intersection hS hS.compl) T.fields.vacuum.1
  rw [ContinuousLinearMap.comp_apply, h1, inter_compl_self, T.energyMomentum.empty] at h2
  exact h2

/-- Labels whose field has an energy gap form a subspace which the symmetries preserve. -/
lemma gap_sub (hT : T.Axioms) : ∃ N : Submodule ℂ L.carrier,
    (∀ l, l ∈ N ↔ ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
        (T.fields.field l f T.fields.vacuum).1 = 0) ∧
    ∀ g g' : T.poincare.Symmetry, g * g' = 1 → g' * g = 1 → ∀ l ∈ N, T.poincare.onLabels g l ∈ N := by
  let Q : Set L.carrier := {l | ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
        (T.fields.field l f T.fields.vacuum).1 = 0}
  refine ⟨⟨⟨⟨Q, ?_⟩, ⟨0, fun f => by simp⟩⟩, ?_⟩, fun l => Iff.rfl, ?_⟩
  · rintro a b ⟨k, hk⟩ ⟨m, hm⟩
    have mo : ∀ {i j : ℕ}, i ≤ j → 1 / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) := fun {i j} hij => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨max k m, fun f => by
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, map_add,
        proj_mono T (mo (le_max_left k m)) (hk f), proj_mono T (mo (le_max_right k m)) (hm f), add_zero]⟩
  · rintro c a ⟨k, hk⟩
    exact ⟨k, fun f => by
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, map_smul, hk, smul_zero]⟩
  · rintro g g' h h' l ⟨k, hk⟩
    have hv : ∀ f, (T.fields.field l f ⟨T.poincare.onStates g' T.fields.vacuum.1, hT.w2.domainInvariant g' T.fields.vacuum.2⟩) =
        T.fields.field l f T.fields.vacuum := fun f => congrArg _ (Subtype.ext (hT.w2.vacuumInvariant g'))
    obtain ⟨c', hc', hg⟩ := gap_mv T hT h (c := 1 / (k + 1 : ℝ)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc'
    refine ⟨m, fun f => proj_mono T hm.le ?_⟩
    rw [fld_mv T hT h h', hv]
    set v := (T.fields.field l (T.poincare.onTests g' f) T.fields.vacuum).1 with hvd
    have h1 := hg (v - inner ℂ T.fields.vacuum.1 v • T.fields.vacuum.1)
      (by rw [map_sub, map_smul, vac_band T hT, smul_zero, sub_zero]; exact hk _)
      (by rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]; simp)
    rw [map_sub, map_smul, hT.w2.vacuumInvariant g, map_sub, map_smul, vac_band T hT, smul_zero, sub_zero] at h1
    exact h1

/-- The boost along a space axis as a symmetry, with its inverse. -/
lemma boost_sym (i : SpaceAxis) (t : ℝ) :
    T.poincare.coordinates.symm (YMGap.Labels.lor i t, 0) * T.poincare.coordinates.symm (YMGap.Labels.lor i (-t), 0) = 1 := by
  apply T.poincare.coordinates.injective
  have h := T.poincare.productCoordinates (T.poincare.coordinates.symm (YMGap.Labels.lor i t, 0))
    (T.poincare.coordinates.symm (YMGap.Labels.lor i (-t), 0))
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [h.1, T.poincare.identityCoordinates.1]
    ext1
    ext1 x
    change YMGap.Labels.boost i t (YMGap.Labels.boost i (-t) x) = x
    rw [← Module.End.mul_apply, ← YMGap.Labels.boost_add, add_neg_cancel, YMGap.Labels.boost_zero]; rfl
  · rw [h.2, T.poincare.identityCoordinates.2, map_zero, add_zero]

/-- The entries of a boost. -/
lemma boost_entry (i : SpaceAxis) (t : ℝ) (k l : Axis) :
    Reconstruction.lorentzMatrix (YMGap.Labels.lor i t) k l = (if k = l then 1 else 0) +
      ((Real.cosh t - 1) * (if l = 3 then 1 else 0) + Real.sinh t * (if l = i.castSucc then 1 else 0)) * (if k = 3 then 1 else 0) +
      (Real.sinh t * (if l = 3 then 1 else 0) + (Real.cosh t - 1) * (if l = i.castSucc then 1 else 0)) * (if k = i.castSucc then 1 else 0) := by
  have h3 : (timeAxis : Axis) = 3 := rfl
  change YMGap.Labels.boost i t (EuclideanSpace.single l 1) k = _
  simp only [YMGap.Labels.boost, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h3]
  simp only [EuclideanSpace.single_apply, eq_comm]

/-- **A subspace which contains the energy density and is kept by boosts contains the stress tensor.** -/
lemma tensor_span {V : Type*} [AddCommGroup V] [Module ℂ V] (N : Submodule ℂ V) (M : Axis → Axis → V)
    (hs : ∀ a b, M a b = M b a) (h33 : M 3 3 ∈ N)
    (hN : ∀ (i : SpaceAxis) (t : ℝ) (a b : Axis), M a b ∈ N →
      ∑ k, ∑ l, (((Reconstruction.lorentzMatrix (YMGap.Labels.lor i t) k a *
        Reconstruction.lorentzMatrix (YMGap.Labels.lor i t) l b : ℝ) : ℂ)) • M k l ∈ N) (a b : Axis) : M a b ∈ N := by
  have hsh : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.2 one_pos).ne'
  have hch : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have e1 : ∀ (i : SpaceAxis) (t : ℝ), ∑ k, ∑ l, (((Reconstruction.lorentzMatrix (YMGap.Labels.lor i t) k 3 *
        Reconstruction.lorentzMatrix (YMGap.Labels.lor i t) l 3 : ℝ) : ℂ)) • M k l =
      ((Real.cosh t ^ 2 : ℝ) : ℂ) • M 3 3 + ((2 * Real.cosh t * Real.sinh t : ℝ) : ℂ) • M 3 i.castSucc +
        ((Real.sinh t ^ 2 : ℝ) : ℂ) • M i.castSucc i.castSucc := fun i t => by
    simp only [boost_entry]
    fin_cases i <;> simp [Fin.sum_univ_four, hs _ (3 : Axis)] <;> module
  have hti : ∀ i : SpaceAxis, M 3 i.castSucc ∈ N ∧ M i.castSucc i.castSucc ∈ N := fun i => by
    have a1 := hN i 1 3 3 h33
    have a2 := hN i (-1) 3 3 h33
    rw [e1] at a1 a2
    rw [Real.cosh_neg, Real.sinh_neg] at a2
    have b1 : ((4 * Real.cosh 1 * Real.sinh 1 : ℝ) : ℂ) • M 3 i.castSucc ∈ N := by
      have := N.sub_mem a1 a2
      convert this using 1
      push_cast; module
    have c1 : M 3 i.castSucc ∈ N := (N.smul_mem_iff (by exact_mod_cast mul_ne_zero (mul_ne_zero four_ne_zero hch) hsh)).1 b1
    have b2 : ((Real.sinh 1 ^ 2 : ℝ) : ℂ) • M i.castSucc i.castSucc ∈ N := by
      have := N.sub_mem (N.sub_mem a1 (N.smul_mem ((Real.cosh 1 ^ 2 : ℝ) : ℂ) h33)) (N.smul_mem ((2 * Real.cosh 1 * Real.sinh 1 : ℝ) : ℂ) c1)
      convert this using 1
      module
    exact ⟨c1, (N.smul_mem_iff (by exact_mod_cast pow_ne_zero 2 hsh)).1 b2⟩
  have e2 : ∀ (t : ℝ) (i j : SpaceAxis), i ≠ j → ∑ k, ∑ l, (((Reconstruction.lorentzMatrix (YMGap.Labels.lor j t) k 3 *
        Reconstruction.lorentzMatrix (YMGap.Labels.lor j t) l i.castSucc : ℝ) : ℂ)) • M k l =
      ((Real.cosh t : ℝ) : ℂ) • M 3 i.castSucc + ((Real.sinh t : ℝ) : ℂ) • M j.castSucc i.castSucc := fun t i j hij => by
    simp only [boost_entry]
    generalize Real.sinh t = sh
    generalize Real.cosh t = ch
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [Fin.sum_univ_four]; done) | (simp [Fin.sum_univ_four]; module)
  have hij : ∀ i j : SpaceAxis, M j.castSucc i.castSucc ∈ N := fun i j => by
    by_cases h : i = j
    · subst h; exact (hti i).2
    · have a1 := hN j 1 3 i.castSucc (hti i).1
      rw [e2 1 i j h] at a1
      have b1 := N.sub_mem a1 (N.smul_mem ((Real.cosh 1 : ℝ) : ℂ) (hti i).1)
      rw [add_sub_cancel_left] at b1
      exact (N.smul_mem_iff (by exact_mod_cast hsh)).1 b1
  refine Fin.lastCases ?_ (fun j => ?_) a <;> refine Fin.lastCases ?_ (fun i => ?_) b
  · exact h33
  · exact (hti i).1
  · rw [hs]; exact (hti j).1
  · exact hij i j

end Boost

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The energy density. -/
def energy : T.Tag := ⟨4, T.stress 3 3⟩

/-- Two points at the origin of space, at Euclidean times `0` and `τ`. -/
def onLine (τ : ℝ) : Points 2 := YMGap.Ray.pr 0 (EuclideanSpace.single (3 : Axis) τ)

/-- **Decay of the energy density on one line gives the mass gap of OpenAI's theory.** -/
theorem mass_gap_of_energy_decay (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws)
    (P : Reconstruction.Phases T)
    (hdec : ∃ (κ : ℝ) (m : ℂ) (B : ℝ), 0 < κ ∧ ∀ τ : ℝ, 1 ≤ τ →
      ‖T.correlation (some T.selected) ![energy T, energy T] (onLine τ) - m‖ ≤ B * Real.exp (-(κ * τ))) :
    ∃ gap : ℝ, 0 < gap ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0 := by
  obtain ⟨κ, m, B, hκ, hd⟩ := hdec
  have hT := hU.axioms
  have hgr := growth T P
  -- the gap of the energy density
  have h33 : ∀ f : YangMills.TestFunction, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < κ}
      (T.theory.fields.field (T.toLabel 4 (T.stress 3 3)) f T.theory.fields.vacuum).1 = 0 := fun f => by
    obtain ⟨G, hG⟩ := YMGap.MeanZero.exT hU
    obtain ⟨r, hr⟩ := adjoint_stress T P 3 3
    let c : T.Tag := ⟨4, r • T.stress 3 3⟩
    have hl : YMGap.MeanZero.lb T ∘ ![c, energy T] = ![T.theory.adjointLabel (T.toLabel 4 (T.stress 3 3)), T.toLabel 4 (T.stress 3 3)] :=
      funext fun i => by
        fin_cases i
        · exact hr
        · rfl
    have hray : ∀ τ : ℝ, 1 ≤ τ → ‖G 2 ![T.theory.adjointLabel (T.toLabel 4 (T.stress 3 3)), T.toLabel 4 (T.stress 3 3)]
        ![0, (τ : ℂ) * Complex.I] 0 - r * m‖ ≤ (‖r‖ * B) * Real.exp (-(κ * τ)) := fun τ hτ => by
      let p : (Fin 2 → ℝ) × (Fin 2 → Space) := (![0, τ], 0)
      have hp : StrictMono p.1 := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        rw [Subsingleton.elim i 0]
        change (0 : ℝ) < τ
        linarith
      have h1 := YMGap.MeanZero.corr_eq T hU hgr hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 ![c, energy T] hp
      have e1 : (fun i => (p.1 i : ℂ) * Complex.I) = ![0, (τ : ℂ) * Complex.I] := funext fun i => by
        fin_cases i <;> simp [p]
      have e2 : (YMGap.MeanZero.tx 2).symm p = onLine τ := by
        apply (YMGap.MeanZero.tx 2).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · change _ = time ((onLine τ).ofLp i)
          fin_cases i <;> simp [p, onLine, YMGap.Ray.pr, time, timeAxis, Fin.last]
        · change _ = spatial ((onLine τ).ofLp i)
          fin_cases i
          · ext j; simp [p, onLine, YMGap.Ray.pr, spatial]
          · ext j
            have : (j.castSucc : Axis) ≠ 3 := (Fin.castSucc_lt_last j).ne
            simp [p, onLine, YMGap.Ray.pr, spatial, this]
      rw [hl, e1, e2] at h1
      have hx : onLine τ ∈ WilsonFamily.separated 2 := by
        rw [← e2]; exact YMGap.MeanZero.tx_sep fun i j h _ => hp.injective h
      obtain ⟨Lc, hLin⟩ := hL.linearInsertion (some T.selected) (onLine τ) hx ![energy T]
      have e : T.correlation (some T.selected) ![c, energy T] (onLine τ) =
          r * T.correlation (some T.selected) ![energy T, energy T] (onLine τ) := by
        have a1 := hLin (r • T.stress 3 3)
        have a2 := hLin (T.stress 3 3)
        rw [map_smul, a2, smul_eq_mul] at a1
        exact a1.symm
      change ‖G 2 _ _ p.2 - _‖ ≤ _
      rw [← h1, e, ← mul_sub, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hd τ hτ) (norm_nonneg r)
    obtain ⟨u, hu, hlim⟩ := YMGap.DimGap.compact_support_dense f
    let Pr := T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < κ}
    have hcont : Continuous fun h : YangMills.TestFunction => Pr (T.theory.fields.field (T.toLabel 4 (T.stress 3 3)) h T.theory.fields.vacuum).1 :=
      Pr.continuous.comp (hT.w1.domain.tempered _ T.theory.fields.vacuum)
    have h0 : ∀ j, Pr (T.theory.fields.field (T.toLabel 4 (T.stress 3 3)) (u j) T.theory.fields.vacuum).1 = 0 := fun j =>
      YMGap.Ray.ray_gap T.theory hT (fun x => translations_fix T P x _) (hG.ok 2 _) (hG.2.2.2 2 _) hκ hray (hu j)
    refine tendsto_nhds_unique ((hcont.tendsto f).comp hlim) ?_
    simp only [Function.comp_def, h0]
    exact tendsto_const_nhds
  -- boosts carry it to every component
  obtain ⟨N, hN, hNi⟩ := gap_sub T.theory hT
  obtain ⟨S1, S2⟩ : (∀ (p : T.theory.poincare.Symmetry) (a b : Axis),
      T.theory.poincare.onLabels p (Reconstruction.minkowskiStress T a b) =
        ∑ i, ∑ j, (((Reconstruction.lorentzMatrix (T.theory.poincare.coordinates p).1 i a *
          Reconstruction.lorentzMatrix (T.theory.poincare.coordinates p).1 j b : ℝ) : ℂ)) • Reconstruction.minkowskiStress T i j) ∧ True := by
    have h : ∀ p : (Σ H : HilbertSpace, WightmanTheory H T.labels), p = ⟨T.H, T.theory⟩ →
        Reconstruction.ContinuedStress T p.2 → Reconstruction.ContinuedStress T T.theory := by
      rintro _ rfl h; exact h
    exact ⟨(h _ P.selectedTheory (P.continuedStress T.selected)).tensor, trivial⟩
  have hw : ∀ i, Reconstruction.wickAxis i ≠ 0 := fun i => by
    unfold Reconstruction.wickAxis; split_ifs <;> simp
  have hM : ∀ a b, Reconstruction.minkowskiStress T a b ∈ N := tensor_span N _ (fun a b => by
      unfold Reconstruction.minkowskiStress
      rw [W.symmetric a b]; congr 2; ring)
    (by
      unfold Reconstruction.minkowskiStress
      rw [map_smul]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hκ
      exact N.smul_mem _ ((hN _).2 ⟨k, fun f => YMGap.MeanZero.proj_mono T.theory hk.le (h33 f)⟩))
    (fun i t a b hab => by
      have h1 := hNi _ _ (boost_sym T.theory i t) (by have := boost_sym T.theory i (-t); rwa [neg_neg] at this) _ hab
      rwa [S1, Homeomorph.apply_symm_apply] at h1)
  have hS : ∀ a b, T.toLabel 4 (T.stress a b) ∈ N := fun a b => by
    have h1 := hM a b
    unfold Reconstruction.minkowskiStress at h1
    rw [map_smul] at h1
    exact (N.smul_mem_iff (mul_ne_zero (neg_ne_zero.2 (hw a)) (hw b))).1 h1
  choose k hk using fun a b => (hN _).1 (hS a b)
  have hs : ∃ k : ℕ, ∀ (a b : Axis) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel 4 (T.stress a b)) f T.theory.fields.vacuum).1 = 0 := by
    refine ⟨∑ a, ∑ b, k a b, fun a b f => YMGap.MeanZero.proj_mono T.theory ?_ (hk a b f)⟩
    have h1 : k a b ≤ ∑ a, ∑ b, k a b :=
      (Finset.single_le_sum (f := fun b => k a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, k a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    have h2 : (k a b : ℝ) ≤ (∑ a, ∑ b, k a b : ℕ) := by exact_mod_cast h1
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨k, hk⟩ := YMGap.StressGap.dim_gap T hU hgr (s0 := T.stress) (e := T.unitAtFour)
    hL.unitOperator (fun n f x hx χ hχ b => ward T hU W n f x hx χ hχ b) hs
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

/-- **OpenAI's theory has a mass gap exactly when its energy density decays on one line.** -/
theorem mass_gap_iff_energy_decay (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws)
    (P : Reconstruction.Phases T) :
    (∃ gap : ℝ, 0 < gap ∧ T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0) ↔
    ∃ (κ : ℝ) (m : ℂ) (B : ℝ), 0 < κ ∧ ∀ τ : ℝ, 1 ≤ τ →
      ‖T.correlation (some T.selected) ![energy T, energy T] (onLine τ) - m‖ ≤ B * Real.exp (-(κ * τ)) := by
  refine ⟨fun h => ?_, mass_gap_of_energy_decay T hU hL W P⟩
  obtain ⟨κ, hκ, h1⟩ := stress_decay_of_mass_gap T hU hL W P h
  obtain ⟨m, A, K, h2⟩ := h1 3 3
  obtain ⟨E, hE0, hE⟩ := YMGap.MeanZero.expo K (half_pos hκ)
  refine ⟨κ / 2, m, |A| * E, half_pos hκ, fun τ hτ => ?_⟩
  have t0 : time ((onLine τ) 0) = 0 := by simp [onLine, YMGap.Ray.pr, time]
  have t1 : time ((onLine τ) 1) = τ := by simp [onLine, YMGap.Ray.pr, time, timeAxis, Fin.last]
  have h3 := h2 (onLine τ) t0 (by rw [t1]; exact hτ)
  rw [t1] at h3
  have hn : ‖onLine τ‖ = τ := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have a0 : ‖(onLine τ) 0‖ = 0 := by simp [onLine, YMGap.Ray.pr]
    have a1 : ‖(onLine τ) 1‖ = τ := by
      simp [onLine, YMGap.Ray.pr, abs_of_nonneg (show (0:ℝ) ≤ τ by linarith)]
    rw [a0, a1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]
  rw [hn] at h3
  refine h3.trans ?_
  have e2 : Real.exp (-(κ * τ)) = Real.exp (-(κ / 2 * τ)) * Real.exp (-(κ / 2 * τ)) := by rw [← Real.exp_add]; congr 1; ring
  have h5 := hE τ (by linarith)
  rw [e2]
  have h6 : (0 : ℝ) ≤ (1 + τ) ^ K := by positivity
  calc _ ≤ |A| * (1 + τ) ^ K * (Real.exp (-(κ / 2 * τ)) * Real.exp (-(κ / 2 * τ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) h6) (by positivity)
    _ = |A| * ((1 + τ) ^ K * Real.exp (-(κ / 2 * τ))) * Real.exp (-(κ / 2 * τ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (abs_nonneg A)) (Real.exp_nonneg _)

end YMGap
end

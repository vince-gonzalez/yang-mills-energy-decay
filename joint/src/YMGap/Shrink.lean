import Mathlib
import YMGap.Tangent
import YMGap.Layers

/-! # The limit of weak coupling for finitely many elements of SU(2)

`W` is a continuous function of finitely many elements of SU(2). It is at least `c` times the sum of their distances from 1, and near 1 it looks like a quadratic form `q / 2` in the tangents. Then `∫ exp(-W / s²)` divided by a power of a constant that only depends on `s`, with one factor for each element, tends to the Gaussian integral `∫ exp(-q / 2)` when `s → 0` (`laplace`). -/

set_option autoImplicit false
open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open YangMillsMassGap.G5A.UGroup (su2)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
namespace YMGap.Ball

variable {L : Type} [Fintype L] [DecidableEq L]

/-- The first coordinates and the other three. -/
def zip4 (L : Type) [Fintype L] : ((L → ℝ) × (L × Fin 3 → ℝ)) ≃L[ℝ] (L → Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p l => Fin.cons (p.1 l) fun i => p.2 (l, i)
      invFun := fun x => (fun l => x l 0, fun p => x p.1 p.2.succ)
      map_add' := fun p q => by
        funext l i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun r p => by
        funext l i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      left_inv := fun p => by simp
      right_inv := fun x => by
        funext l i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }

lemma zip4_zero (p : (L → ℝ) × (L × Fin 3 → ℝ)) (l : L) : zip4 L p l 0 = p.1 l := rfl
lemma zip4_succ (p : (L → ℝ) × (L × Fin 3 → ℝ)) (l : L) (i : Fin 3) : zip4 L p l i.succ = p.2 (l, i) := rfl

theorem zip4_mp : MeasurePreserving (zip4 L) (volume : Measure ((L → ℝ) × (L × Fin 3 → ℝ))) (volume : Measure (L → Fin 4 → ℝ)) := by
  have hm : Measurable (zip4 L) := (zip4 L).continuous.measurable
  refine ⟨hm, ?_⟩
  haveI : Measure.IsAddHaarMeasure (volume : Measure ((L → ℝ) × (L × Fin 3 → ℝ))) := by
    haveI h1 : Measure.IsAddHaarMeasure (volume : Measure (L → ℝ)) := isAddHaarMeasure_volume_pi L
    haveI h2 : Measure.IsAddHaarMeasure (volume : Measure (L × Fin 3 → ℝ)) := isAddHaarMeasure_volume_pi _
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure (L → ℝ)) (volume : Measure (L × Fin 3 → ℝ))
  haveI : Measure.IsAddHaarMeasure (volume : Measure (L → Fin 4 → ℝ)) := by
    haveI h1 : Measure.IsAddHaarMeasure (volume : Measure (Fin 4 → ℝ)) := isAddHaarMeasure_volume_pi _
    exact Measure.pi.isAddHaarMeasure (fun _ : L => (volume : Measure (Fin 4 → ℝ)))
  haveI : Measure.IsAddHaarMeasure ((volume : Measure ((L → ℝ) × (L × Fin 3 → ℝ))).map (zip4 L)) := (zip4 L).isAddHaarMeasure_map _
  have e := Measure.isAddLeftInvariant_eq_smul ((volume : Measure ((L → ℝ) × (L × Fin 3 → ℝ))).map (zip4 L)) (volume : Measure (L → Fin 4 → ℝ))
  set c := Measure.addHaarScalarFactor ((volume : Measure ((L → ℝ) × (L × Fin 3 → ℝ))).map (zip4 L)) (volume : Measure (L → Fin 4 → ℝ))
  set Q : Set (L → Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc 0 1 with hQ
  have mQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have vQ : (volume : Measure (L → Fin 4 → ℝ)) Q = 1 := by
    rw [hQ, volume_pi_pi]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [volume_pi_pi]; simp
  have pQ : zip4 L ⁻¹' Q = (Set.pi Set.univ fun _ => Set.Icc 0 1) ×ˢ (Set.pi Set.univ fun _ => Set.Icc 0 1) := by
    ext p
    simp only [hQ, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, Prod.forall]
    constructor
    · intro h
      exact ⟨fun l => h l 0, fun l i => h l i.succ⟩
    · rintro ⟨h1, h2⟩ l i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h1 l
      · exact h2 l j
  have uQ : ((volume : Measure ((L → ℝ) × (L × Fin 3 → ℝ))).map (zip4 L)) Q = 1 := by
    rw [Measure.map_apply hm mQ, pQ, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi]
    simp
  have c1 : (c : ℝ≥0∞) = 1 := by
    have := congrArg (fun m : Measure (L → Fin 4 → ℝ) => m Q) e
    simp only [Measure.smul_apply, uQ, vQ, ENNReal.smul_def, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [e]
  have c1' : c = 1 := by exact_mod_cast c1
  rw [c1', one_smul]

/-- The constant of one element. -/
def unit (s : ℝ) : ℝ := s ^ 3 * (volume ball).toReal⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3

lemma quarter_pos : 0 < ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; norm_num

lemma unit_pos {s : ℝ} (s0 : 0 < s) : 0 < unit s :=
  mul_pos (mul_pos (by positivity) (inv_pos.2 (ENNReal.toReal_pos ball_pos.ne' ball_fin))) quarter_pos

/-- All elements in the stretched ball. -/
def box (L : Type) (s : ℝ) : Set (L → Fin 4 → ℝ) := {x | ∀ l, squeeze s (x l) ∈ ball}

lemma box_meas (s : ℝ) : MeasurableSet (box L s) := by
  have : box L s = ⋂ l, (fun x : L → Fin 4 → ℝ => squeeze s (x l)) ⁻¹' ball := by ext; simp [box]
  rw [this]
  exact MeasurableSet.iInter fun l => ((squeeze_cont s).comp (continuous_apply l)).measurable ball_meas

/-- The Haar integral in the stretched coordinates. -/
theorem haar_box {s : ℝ} (s0 : 0 < s) {F : (L → su2.carrier) → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂(Measure.pi fun _ : L => haarG su2) = (s ^ 3 * (volume ball).toReal⁻¹) ^ Fintype.card L * ∫ x in box L s, F fun l => pt (squeeze s (x l)) := by
  set a : ℝ≥0∞ := ENNReal.ofReal (s ^ 3) * (volume ball)⁻¹ with ha
  have at' : a ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 ball_pos.ne')
  set A := squeeze s ⁻¹' ball with hA
  have gm : Measurable fun x : Fin 4 → ℝ => pt (squeeze s x) := pt_meas.comp (squeeze_cont s).measurable
  have hs := haar_scaled s0
  have a0 : a ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' (ENNReal.inv_ne_zero.2 ball_fin)
  have fin : volume A ≠ ∞ := fun h => by
    have := congrArg (fun m : Measure su2.carrier => m Set.univ) hs
    simp only [measure_univ, Measure.smul_apply, Measure.map_apply gm MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul] at this
    rw [← hA, h, ENNReal.mul_top a0] at this
    exact ENNReal.one_ne_top this
  haveI : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact fin.lt_top⟩
  haveI : IsFiniteMeasure ((volume.restrict A).map fun x => pt (squeeze s x)) := inferInstance
  have p1 : (Measure.pi fun _ : L => haarG su2) = a ^ Fintype.card L • Measure.pi fun _ : L => (volume.restrict A).map fun x => pt (squeeze s x) := by
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.smul_apply, Measure.pi_pi, hs]
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have p2 : (Measure.pi fun _ : L => (volume.restrict A).map fun x => pt (squeeze s x)) = ((volume : Measure (L → Fin 4 → ℝ)).restrict (box L s)).map fun x l => pt (squeeze s (x l)) := by
    rw [← Measure.pi_map_pi fun _ => gm.aemeasurable, ← Measure.restrict_pi_pi]
    congr 1
    congr 1
    ext x; simp [box, hA]
  have gm' : Measurable fun (x : L → Fin 4 → ℝ) l => pt (squeeze s (x l)) := measurable_pi_lambda _ fun l => gm.comp (measurable_pi_apply l)
  rw [p1, integral_smul_measure, p2, integral_map gm'.aemeasurable hF.aestronglyMeasurable, ENNReal.toReal_pow, smul_eq_mul]
  congr 2
  rw [ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv]

/-- The Gaussian integral with the first coordinates. -/
theorem front {q : (L × Fin 3 → ℝ) → ℝ} (hq : Continuous q) (hi : Integrable fun w => Real.exp (-(q w / 2))) :
    ∫ x in {x : L → Fin 4 → ℝ | ∀ l, x l 0 ∈ Set.Ioo (0 : ℝ) 1}, Real.exp (-(q (fun p => x p.1 p.2.succ / x p.1 0) / 2)) =
      (∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3) ^ Fintype.card L * ∫ w, Real.exp (-(q w / 2)) := by
  set I : Set (L → ℝ) := Set.pi Set.univ fun _ => Set.Ioo 0 1 with hI
  have mI : MeasurableSet I := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have em : MeasurableEmbedding (zip4 L) := (zip4 L).toHomeomorph.measurableEmbedding
  have pre : zip4 L ⁻¹' {x : L → Fin 4 → ℝ | ∀ l, x l 0 ∈ Set.Ioo (0 : ℝ) 1} = I ×ˢ Set.univ := by
    ext p; simp [hI, zip4_zero]
  rw [← zip4_mp.setIntegral_preimage_emb em, pre]
  show ∫ p : (L → ℝ) × (L × Fin 3 → ℝ) in I ×ˢ Set.univ, Real.exp (-(q (fun r => p.2 r / p.1 r.1) / 2)) ∂(volume.prod volume) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  -- the inner integral
  have inner : ∀ a ∈ I, ∫ w : L × Fin 3 → ℝ, Real.exp (-(q (fun r => w r / a r.1) / 2)) = (∏ l, a l ^ 3) * ∫ w, Real.exp (-(q w / 2)) := fun a ha => by
    have a0 : ∀ l, 0 < a l := fun l => (ha l trivial).1
    have dt : (Matrix.diagonal fun r : L × Fin 3 => a r.1).det = ∏ l, a l ^ 3 := by
      rw [Matrix.det_diagonal, Fintype.prod_prod_type]; simp
    have dp : 0 < ∏ l, a l ^ 3 := Finset.prod_pos fun l _ => pow_pos (a0 l) 3
    have v := Real.smul_map_diagonal_volume_pi (D := fun r : L × Fin 3 => a r.1) (by rw [dt]; exact dp.ne')
    rw [dt, abs_of_pos dp] at v
    have lm : Measurable (Matrix.toLin' (Matrix.diagonal fun r : L × Fin 3 => a r.1)) := (LinearMap.continuous_of_finiteDimensional _).measurable
    have fm : Continuous fun w : L × Fin 3 → ℝ => Real.exp (-(q (fun r => w r / a r.1) / 2)) := by fun_prop
    conv_lhs => rw [← v]
    rw [integral_smul_measure, integral_map lm.aemeasurable fm.aestronglyMeasurable, ENNReal.toReal_ofReal dp.le, smul_eq_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have : (fun r : L × Fin 3 => Matrix.toLin' (Matrix.diagonal fun r : L × Fin 3 => a r.1) w r / a r.1) = w := funext fun r => by
      rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal, mul_div_cancel_left₀ _ (a0 r.1).ne']
    show Real.exp (-(q (fun r : L × Fin 3 => Matrix.toLin' (Matrix.diagonal fun r : L × Fin 3 => a r.1) w r / a r.1) / 2)) = _
    rw [this]
  have ii : Integrable (fun p : (L → ℝ) × (L × Fin 3 → ℝ) => Real.exp (-(q (fun r => p.2 r / p.1 r.1) / 2))) ((volume.restrict I).prod volume) := by
    have ms : AEStronglyMeasurable (fun p : (L → ℝ) × (L × Fin 3 → ℝ) => Real.exp (-(q (fun r => p.2 r / p.1 r.1) / 2))) ((volume.restrict I).prod volume) := by
      refine Measurable.aestronglyMeasurable (Real.measurable_exp.comp (((hq.measurable.comp (measurable_pi_lambda _ fun r => ?_)).div_const 2).neg))
      exact ((measurable_pi_apply r).comp measurable_snd).div ((measurable_pi_apply r.1).comp measurable_fst)
    rw [integrable_prod_iff ms]
    constructor
    · rw [ae_restrict_iff' mI]
      refine Eventually.of_forall fun a ha => ?_
      refine Integrable.of_integral_ne_zero ?_
      rw [inner a ha]
      have a0 : ∀ l, 0 < a l := fun l => (ha l trivial).1
      refine mul_ne_zero (Finset.prod_pos fun l _ => pow_pos (a0 l) 3).ne' (integral_exp_pos hi).ne'
    · have e : ∀ a ∈ I, ∫ w : L × Fin 3 → ℝ, ‖Real.exp (-(q (fun r => w r / a r.1) / 2))‖ = (∏ l, a l ^ 3) * ∫ w, Real.exp (-(q w / 2)) := fun a ha => by
        simp only [Real.norm_eq_abs, Real.abs_exp]; exact inner a ha
      have f : IntegrableOn (fun a : L → ℝ => (∏ l, a l ^ 3) * ∫ w, Real.exp (-(q w / 2))) I := by
        have k : Continuous fun a : L → ℝ => (∏ l, a l ^ 3) * ∫ w, Real.exp (-(q w / 2)) := by fun_prop
        exact (k.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)
      exact f.congr_fun (fun a ha => (e a ha).symm) mI
  rw [integral_prod _ ii]
  show ∫ a in I, ∫ w : L × Fin 3 → ℝ, Real.exp (-(q (fun r => w r / a r.1) / 2)) = _
  rw [setIntegral_congr_fun mI inner, integral_mul_const]
  congr 1
  rw [hI, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun (_ : L) (t : ℝ) => t ^ 3), Finset.prod_const, Finset.card_univ]

/-- **The Laplace Theorem for SU(2).** The weight may change along the family, and the lower bound may fail by a multiple of `s ^ 2`. -/
theorem laplace_family {α : Type} {m : Filter α} [m.IsCountablyGenerated] {s : α → ℝ} (ms : Tendsto s m (𝓝[>] 0)) {W : α → (L → su2.carrier) → ℝ} (hW : ∀ a, Continuous (W a)) {c D : ℝ} (c0 : 0 < c)
    (low : ∀ᶠ a in m, ∀ U, c * ∑ l, gap (U l) ≤ W a U + D * s a ^ 2)
    {q : (L × Fin 3 → ℝ) → ℝ} (hq : Continuous q) (hi : Integrable fun w => Real.exp (-(q w / 2)))
    (lim : ∀ (U : α → L → su2.carrier) (y : L × Fin 3 → ℝ), (∀ l, Tan m s (fun a => U a l) fun i => y (l, i)) → Tendsto (fun a => (s a ^ 2)⁻¹ * W a (U a)) m (𝓝 (q y / 2))) :
    Tendsto (fun a => (∫ U, Real.exp (-((s a ^ 2)⁻¹ * W a U)) ∂(Measure.pi fun _ : L => haarG su2)) / unit (s a) ^ Fintype.card L) m (𝓝 (∫ w, Real.exp (-(q w / 2)))) := by
  have mp : ∀ᶠ a in m, 0 < s a := ms.eventually self_mem_nhdsWithin
  set K := ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 3 with hK
  have K0 : 0 < K := quarter_pos
  set Fr : Set (L → Fin 4 → ℝ) := {x | ∀ l, x l 0 ∈ Set.Ioo (0 : ℝ) 1} with hFr
  have mFr : MeasurableSet Fr := by
    have : Fr = ⋂ l, (fun x : L → Fin 4 → ℝ => x l 0) ⁻¹' Set.Ioo 0 1 := by ext; simp [hFr]
    rw [this]
    exact MeasurableSet.iInter fun l => ((measurable_pi_apply 0).comp (measurable_pi_apply l)) measurableSet_Ioo
  set f : α → (L → Fin 4 → ℝ) → ℝ := fun a => (box L (s a)).indicator fun x => Real.exp (-((s a ^ 2)⁻¹ * W a fun l => pt (squeeze (s a) (x l)))) with hf
  set f0 : (L → Fin 4 → ℝ) → ℝ := Fr.indicator fun x => Real.exp (-(q (fun p => x p.1 p.2.succ / x p.1 0) / 2)) with hf0
  set h : Fin 4 → ℝ → ℝ := fun i t => if i = 0 then (Set.Icc (-1 : ℝ) 1).indicator (fun _ => 1) t else Real.exp (-(c / 2) * t ^ 2) with hh
  have hint : ∀ i, Integrable (h i) := fun i => by
    by_cases i0 : i = 0
    · have : h i = (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by funext t; simp [hh, i0]
      rw [this]
      exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · have : h i = fun t => Real.exp (-(c / 2) * t ^ 2) := by funext t; simp [hh, i0]
      rw [this]; exact integrable_exp_neg_mul_sq (by positivity)
  have bint : Integrable fun x : L → Fin 4 → ℝ => ∏ l, ∏ i, h i (x l i) := Integrable.fintype_prod (f := fun (_ : L) (z : Fin 4 → ℝ) => ∏ i, h i (z i)) fun _ => Integrable.fintype_prod hint
  have gm : ∀ s, Measurable fun (x : L → Fin 4 → ℝ) l => pt (squeeze s (x l)) := fun s => measurable_pi_lambda _ fun l => (pt_meas.comp (squeeze_cont s).measurable).comp (measurable_pi_apply l)
  have nz : ∀ᵐ x : L → Fin 4 → ℝ, ∀ l, x l 0 ≠ 0 ∧ x l 0 ≠ 1 := by
    rw [ae_all_iff]; intro l
    have t : ∀ r : ℝ, ∀ᵐ x : L → Fin 4 → ℝ, x l 0 ≠ r := fun r => by
      have a : ∀ᵐ z : Fin 4 → ℝ, z 0 ≠ r := (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) 0).ae (p := fun t => t ≠ r) (by simp [ae_iff])
      exact (Measure.quasiMeasurePreserving_eval (fun _ : L => (volume : Measure (Fin 4 → ℝ))) l).ae a
    filter_upwards [t 0, t 1] with x h0 h1 using ⟨h0, h1⟩
  have dom : Tendsto (fun a => ∫ x, f a x) m (𝓝 (∫ x, f0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp D * ∏ l, ∏ i, h i (x l i)) ?_ ?_ (bint.const_mul _) ?_
    · refine Eventually.of_forall fun a => ?_
      exact ((Real.measurable_exp.comp ((((hW a).measurable.comp (gm (s a))).const_mul _).neg)).indicator (box_meas (s a))).aestronglyMeasurable
    · filter_upwards [mp, low] with a ha low
      obtain ⟨s, hs⟩ : ∃ t, t = s a := ⟨_, rfl⟩
      have s0 : 0 < s := hs ▸ ha
      rw [← hs] at low
      filter_upwards [nz] with x hx
      have hnn : ∀ l i, 0 ≤ h i (x l i) := fun l i => by
        simp only [hh]; split_ifs
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
        · exact (Real.exp_pos _).le
      by_cases hb : x ∈ box L s
      · simp only [hf, ← hs, Set.indicator_of_mem hb, Real.norm_eq_abs, Real.abs_exp]
        have n : ∀ l, r2 (squeeze s (x l)) ≠ 0 := fun l => by
          rw [squeeze_r2]; have := pow_pos (abs_pos.2 (hx l).1) 2; rw [sq_abs] at this; positivity
        have each : ∀ l, ∏ i, h i (x l i) = Real.exp (-(c / 2 * (x l 1 ^ 2 + x l 2 ^ 2 + x l 3 ^ 2))) := fun l => by
          have i1 : x l 0 ∈ Set.Icc (-1 : ℝ) 1 := by
            have := hb l
            have r : r2 (squeeze s (x l)) < 1 := this
            rw [squeeze_r2] at r
            have : x l 0 ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg s) (by positivity : 0 ≤ x l 1 ^ 2 + x l 2 ^ 2 + x l 3 ^ 2)]
            exact ⟨by nlinarith, by nlinarith⟩
          rw [Fin.prod_univ_four]
          have h0 : h 0 (x l 0) = 1 := by simp only [hh, if_true]; rw [Set.indicator_of_mem i1]
          have h1 : h 1 (x l 1) = Real.exp (-(c / 2) * x l 1 ^ 2) := by simp [hh]
          have h2 : h 2 (x l 2) = Real.exp (-(c / 2) * x l 2 ^ 2) := by simp [hh]
          have h3 : h 3 (x l 3) = Real.exp (-(c / 2) * x l 3 ^ 2) := by simp [hh]
          rw [h0, h1, h2, h3, one_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        simp only [each]
        rw [← Real.exp_sum, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [Finset.sum_neg_distrib]
        have a := low fun l => pt (squeeze s (x l))
        have b : ∑ l, s ^ 2 * (x l 1 ^ 2 + x l 2 ^ 2 + x l 3 ^ 2) / 2 ≤ ∑ l, gap (pt (squeeze s (x l))) := Finset.sum_le_sum fun l _ => pt_low (hb l) (n l)
        have e : ∑ l, c / 2 * (x l 1 ^ 2 + x l 2 ^ 2 + x l 3 ^ 2) = (s ^ 2)⁻¹ * (c * ∑ l, s ^ 2 * (x l 1 ^ 2 + x l 2 ^ 2 + x l 3 ^ 2) / 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by field_simp
        rw [e]
        have k := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left b c0.le).trans a) (by positivity : 0 ≤ (s ^ 2)⁻¹)
        have z : (s ^ 2)⁻¹ * (D * s ^ 2) = D := by field_simp
        rw [mul_add (s ^ 2)⁻¹, z] at k
        linarith
      · simp only [hf, ← hs, Set.indicator_of_notMem hb, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le <| Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun i _ => hnn l i
    · filter_upwards [nz] with x hx
      by_cases back : ∃ l, x l 0 < 0
      · obtain ⟨l, hl⟩ := back
        have z : f0 x = 0 := Set.indicator_of_notMem (fun h : x ∈ Fr => absurd (h l).1 (not_lt.2 hl.le)) _
        rw [z]
        have up0 : Tendsto (fun s : ℝ => Real.exp (-((s ^ 2)⁻¹ * c))) (𝓝[>] 0) (𝓝 0) := by
          refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_mul_const c0 ?_)
          have a : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
              rw [zero_pow two_ne_zero] at this
              exact this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with s hs using pow_pos (show (0 : ℝ) < s from hs) 2
          exact tendsto_inv_nhdsGT_zero.comp a
        have up := (up0.comp ms).const_mul (Real.exp D)
        rw [mul_zero] at up
        refine squeeze_zero' (Eventually.of_forall fun s => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) ?_ up
        filter_upwards [mp, low] with a ha low
        refine (Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) x).trans ?_
        show _ ≤ Real.exp D * Real.exp (-((s a ^ 2)⁻¹ * c))
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have t := (pt_back hl (s a)).trans (Finset.single_le_sum (f := fun l => gap (pt (squeeze (s a) (x l)))) (fun l _ => gap_nonneg _) (Finset.mem_univ l))
        have k := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left t c0.le).trans (low _)) (by positivity : 0 ≤ (s a ^ 2)⁻¹)
        have z : (s a ^ 2)⁻¹ * (D * s a ^ 2) = D := by field_simp
        rw [mul_add (s a ^ 2)⁻¹, z, mul_one] at k
        linarith
      · push Not at back
        have pos : ∀ l, 0 < x l 0 := fun l => lt_of_le_of_ne (back l) (hx l).1.symm
        have main : Tendsto (fun a => Real.exp (-((s a ^ 2)⁻¹ * W a fun l => pt (squeeze (s a) (x l))))) m (𝓝 (Real.exp (-(q (fun p => x p.1 p.2.succ / x p.1 0) / 2)))) := by
          refine (Real.continuous_exp.tendsto _).comp (Tendsto.neg (lim (fun a l => pt (squeeze (s a) (x l))) _ fun l => ?_))
          have t := pt_tan (pos l)
          have e : (fun i : Fin 3 => x l i.succ / x l 0) = ![x l 1 / x l 0, x l 2 / x l 0, x l 3 / x l 0] := by funext i; fin_cases i <;> rfl
          show Tan m s (fun a => pt (squeeze (s a) (x l))) fun i : Fin 3 => x l i.succ / x l 0
          rw [e]; exact Tendsto.comp t ms
        have con : ∀ l, Tendsto (fun s => r2 (squeeze s (x l))) (𝓝[>] 0) (𝓝 (x l 0 ^ 2)) := fun l => by
          have c1 : Continuous fun s : ℝ => x l 0 ^ 2 + s ^ 2 * (x l 1 ^ 2 + x l 2 ^ 2 + x l 3 ^ 2) := by fun_prop
          have := c1.tendsto 0
          simp only [zero_pow two_ne_zero, zero_mul, add_zero] at this
          exact (this.mono_left nhdsWithin_le_nhds).congr fun s => (squeeze_r2 s _).symm
        by_cases big : ∃ l, 1 < x l 0
        · obtain ⟨l, hl⟩ := big
          have z : f0 x = 0 := Set.indicator_of_notMem (fun h : x ∈ Fr => absurd (h l).2 (not_lt.2 hl.le)) _
          rw [z]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ms.eventually ((con l).eventually (lt_mem_nhds (by nlinarith : (1 : ℝ) < x l 0 ^ 2)))] with a hs
          exact (Set.indicator_of_notMem (fun h : x ∈ box L (s a) => absurd (show r2 (squeeze (s a) (x l)) < 1 from h l) (not_lt.2 hs.le)) _).symm
        · push Not at big
          have lt1 : ∀ l, x l 0 < 1 := fun l => lt_of_le_of_ne (big l) (hx l).2
          have z : f0 x = Real.exp (-(q (fun p => x p.1 p.2.succ / x p.1 0) / 2)) := Set.indicator_of_mem (show x ∈ Fr from fun l => ⟨pos l, lt1 l⟩) _
          rw [z]
          refine main.congr' ?_
          have all : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ l, r2 (squeeze s (x l)) < 1 := eventually_all.2 fun l => (con l).eventually (gt_mem_nhds (by nlinarith [pos l, lt1 l] : x l 0 ^ 2 < 1))
          filter_upwards [ms.eventually all] with a hs
          have mm : x ∈ box L (s a) := hs
          simp only [hf, Set.indicator_of_mem mm]
  have v0 : ∫ x, f0 x = K ^ Fintype.card L * ∫ w, Real.exp (-(q w / 2)) := by
    rw [hf0, integral_indicator mFr]; exact front hq hi
  rw [v0] at dom
  have fin := dom.div_const (K ^ Fintype.card L)
  rw [mul_div_cancel_left₀ _ (pow_pos K0 _).ne'] at fin
  refine fin.congr' ?_
  filter_upwards [mp] with a s0
  have V0 : 0 < (volume ball).toReal⁻¹ := inv_pos.2 (ENNReal.toReal_pos ball_pos.ne' ball_fin)
  rw [haar_box s0 (F := fun U => Real.exp (-((s a ^ 2)⁻¹ * W a U))) (Real.continuous_exp.comp (continuous_const.mul (hW a)).neg), ← integral_indicator (box_meas (s a))]
  show (∫ x, f a x) / K ^ Fintype.card L = (s a ^ 3 * (volume ball).toReal⁻¹) ^ Fintype.card L * (∫ x, f a x) / (s a ^ 3 * (volume ball).toReal⁻¹ * K) ^ Fintype.card L
  rw [mul_pow _ K]
  exact (mul_div_mul_left _ _ (pow_pos (mul_pos (pow_pos s0 3) V0) (Fintype.card L)).ne').symm

/-- The case of one weight. -/
theorem laplace {W : (L → su2.carrier) → ℝ} (hW : Continuous W) {c : ℝ} (c0 : 0 < c) (low : ∀ U, c * ∑ l, gap (U l) ≤ W U)
    {q : (L × Fin 3 → ℝ) → ℝ} (hq : Continuous q) (hi : Integrable fun w => Real.exp (-(q w / 2)))
    (lim : ∀ (U : ℝ → L → su2.carrier) (y : L × Fin 3 → ℝ), (∀ l, Tan (𝓝[>] 0) id (fun s => U s l) fun i => y (l, i)) → Tendsto (fun s => (s ^ 2)⁻¹ * W (U s)) (𝓝[>] 0) (𝓝 (q y / 2))) :
    Tendsto (fun s => (∫ U, Real.exp (-((s ^ 2)⁻¹ * W U)) ∂(Measure.pi fun _ : L => haarG su2)) / unit s ^ Fintype.card L) (𝓝[>] 0) (𝓝 (∫ w, Real.exp (-(q w / 2)))) :=
  laplace_family (s := id) (D := 0) tendsto_id (fun _ => hW) c0 (Eventually.of_forall fun _ U => by rw [zero_mul, add_zero]; exact low U) hq hi lim

end YMGap.Ball
end
#print axioms YMGap.Ball.laplace_family

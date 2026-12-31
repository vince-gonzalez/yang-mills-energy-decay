import YMGap.Definitions
import YMGap.Support
import YMGap.Laplace
import YMGap.MeanZero
import YMGap.WardDecay
import YMGap.TwoPoint

/-! # A gap from decay of the two-point function on one line

The two-point function of a field at Euclidean time distance `δ`, minus its value at `2 δ`, is a
positive kernel. So it is largest on the diagonal: decay for two points at the same place in space
gives the same decay for all pairs of points, and then a gap. -/

noncomputable section
open OpenAI YangMills
open MeasureTheory Set Filter Metric SchwartzMap ContDiff
open scoped Topology ContDiff InnerProductSpace NNReal

namespace YMGap.Ray
open YMGap.MeanZero YMGap.Support YMGap.TwoPoint
open YMGap.WardDecay (tpt cov_field)

/-- A Laplace transform which tends to a constant at an exponential rate comes from a measure without mass in a band. -/
lemma no_band2 {μ : Measure Spacetime} [IsFiniteMeasure μ] (h0 : ∀ᵐ p ∂μ, 0 ≤ p 3) {κ B : ℝ}
    (h : ∀ δ : ℝ, 2 ≤ δ → (∫ p : Spacetime, Real.exp (-(δ * p 3)) ∂μ) - ∫ p : Spacetime, Real.exp (-(2 * δ * p 3)) ∂μ ≤
      2 * B * Real.exp (-(κ * δ))) :
    μ {p | 0 < p 3 ∧ p 3 < κ} = 0 := by
  have hm : Measurable fun p : Spacetime => p 3 := by fun_prop
  have hint : ∀ δ : ℝ, 0 ≤ δ → Integrable (fun p : Spacetime => Real.exp (-(δ * p 3))) μ := fun δ hδ => by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [h0] with p hp
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith
  have key : ∀ n : ℕ, μ {p | 1 / ((n : ℝ) + 1) ≤ p 3 ∧ p 3 ≤ κ - 1 / ((n : ℝ) + 1)} = 0 := fun n => by
    let η : ℝ := 1 / ((n : ℝ) + 1)
    have hη : 0 < η := by positivity
    let S : Set Spacetime := {p | η ≤ p 3 ∧ p 3 ≤ κ - η}
    have hS : MeasurableSet S := (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
    let c : ℝ := 1 - Real.exp (-(2 * η))
    have hc : 0 < c := by simp only [c]; rw [sub_pos, Real.exp_lt_one_iff]; linarith
    have h1 : ∀ δ : ℝ, 2 ≤ δ → c * μ.real S ≤ 2 * B * Real.exp (-(η * δ)) := fun δ hδ => by
      have hδ0 : 0 ≤ δ := by linarith
      have e1 := h δ hδ
      have e2 : ∫ p : Spacetime, S.indicator (fun _ => Real.exp (-((κ - η) * δ)) * c) p ∂μ ≤
          ∫ p : Spacetime, (Real.exp (-(δ * p 3)) - Real.exp (-(2 * δ * p 3))) ∂μ := by
        refine integral_mono_ae ((integrable_const _).indicator hS) ((hint δ hδ0).sub (hint (2 * δ) (by linarith))) ?_
        filter_upwards [h0] with p hp
        have b0 : Real.exp (-(2 * δ * p 3)) = Real.exp (-(δ * p 3)) * Real.exp (-(δ * p 3)) := by rw [← Real.exp_add]; congr 1; ring
        have b1 : Real.exp (-(δ * p 3)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
        by_cases hpS : p ∈ S
        · rw [Set.indicator_of_mem hpS, b0]
          have b2 : Real.exp (-((κ - η) * δ)) ≤ Real.exp (-(δ * p 3)) := Real.exp_le_exp.2 (by nlinarith [hpS.2])
          have b3 : Real.exp (-(δ * p 3)) ≤ Real.exp (-(2 * η)) := Real.exp_le_exp.2 (by nlinarith [hpS.1])
          calc _ ≤ Real.exp (-(δ * p 3)) * (1 - Real.exp (-(δ * p 3))) :=
                mul_le_mul b2 (by simp only [c]; linarith) hc.le (Real.exp_nonneg _)
            _ = _ := by ring
        · rw [Set.indicator_of_notMem hpS, b0]
          nlinarith [Real.exp_nonneg (-(δ * p 3))]
      rw [integral_indicator_const _ hS, integral_sub (hint δ hδ0) (hint (2 * δ) (by linarith)), smul_eq_mul] at e2
      have e3 := e2.trans e1
      have e4 : Real.exp (-(κ * δ)) = Real.exp (-((κ - η) * δ)) * Real.exp (-(η * δ)) := by rw [← Real.exp_add]; congr 1; ring
      rw [e4] at e3
      have e5 := Real.exp_pos (-((κ - η) * δ))
      refine le_of_mul_le_mul_left ?_ e5
      calc _ = μ.real S * (Real.exp (-((κ - η) * δ)) * c) := by ring
        _ ≤ _ := e3
        _ = _ := by ring
    have h2 : Tendsto (fun δ : ℝ => 2 * B * Real.exp (-(η * δ))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)).const_mul (2 * B)
      simpa [Function.comp_def] using this
    have h3 : c * μ.real S ≤ 0 := ge_of_tendsto h2 ((eventually_ge_atTop 2).mono h1)
    have h4 : μ.real S = 0 := le_antisymm (by by_contra hh; push Not at hh; exact absurd h3 (not_le.2 (mul_pos hc hh))) measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h4
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null key)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hp.1 (sub_pos.2 hp.2))
  exact mem_iUnion.2 ⟨n, (hn.trans_le (min_le_left _ _)).le, by have := hn.trans_le (min_le_right _ _); linarith⟩

section Kernel

/-- The integral of a product over pairs of points. -/
lemma tens (𝕜 : Type*) [RCLike 𝕜] : ∀ f g : Spacetime → 𝕜, ∫ x : Points 2, f (x.ofLp 0) * g (x.ofLp 1) =
    (Measure.addHaarScalarFactor ((volume : Measure (Points 2)).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Spacetime)))
      (volume : Measure (Fin 2 → Spacetime))) • ((∫ v, f v) * ∫ v, g v) := by
  intro f g
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Spacetime)
  let μ : Measure (Fin 2 → Spacetime) := (volume : Measure (Points 2)).map e
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have h1 : ∫ x : Points 2, f (x.ofLp 0) * g (x.ofLp 1) = ∫ y, f (y 0) * g (y 1) ∂μ :=
    (e.toHomeomorph.measurableEmbedding.integral_map fun y : Fin 2 → Spacetime => f (y 0) * g (y 1)).symm
  have h2 : μ = Measure.addHaarScalarFactor μ (volume : Measure (Fin 2 → Spacetime)) • (volume : Measure (Fin 2 → Spacetime)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have h3 : ∫ y : Fin 2 → Spacetime, f (y 0) * g (y 1) = (∫ v, f v) * ∫ v, g v := by
    have := integral_fintype_prod_volume_eq_prod (𝕜 := 𝕜) (fun i : Fin 2 => (![f, g] i : Spacetime → 𝕜))
    simpa [Fin.prod_univ_two] using this
  rw [h1, h2, integral_smul_nnreal_measure, h3]

/-- The constant in `tens`. -/
def cc : ℝ≥0 := Measure.addHaarScalarFactor ((volume : Measure (Points 2)).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Spacetime)))
      (volume : Measure (Fin 2 → Spacetime))

lemma cc_pos : 0 < cc := by
  have : ((volume : Measure (Points 2)).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Spacetime))).IsAddHaarMeasure :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Spacetime)).isAddHaarMeasure_map volume
  exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

/-- A test of mass one near a point. -/
structure Near (p : Spacetime) (u : YangMills.TestFunction) (δ : ℝ) : Prop where
  one : ∫ v, u v = 1
  abs : ∫ v, ‖u v‖ = 1
  supp : ∀ v, u v ≠ 0 → ‖v - p‖ < δ

lemma Near.compact {p : Spacetime} {u : YangMills.TestFunction} {δ : ℝ} (h : Near p u δ) : HasCompactSupport (u : Spacetime → ℂ) := by
  refine HasCompactSupport.intro (isCompact_closedBall p δ) fun v hv => ?_
  by_contra h0
  exact hv (by rw [mem_closedBall, dist_eq_norm]; exact (h.supp v h0).le)

lemma Near.conj {p : Spacetime} {u : YangMills.TestFunction} {δ : ℝ} (h : Near p u δ) : Near p (conjugateTest u) δ := by
  have e : ∀ v, conjugateTest u v = (starRingEnd ℂ) (u v) := fun _ => rfl
  refine ⟨?_, ?_, fun v hv => h.supp v fun h0 => hv (by rw [e, h0, map_zero])⟩
  · simp only [e]; rw [integral_conj, h.one, map_one]
  · simp only [e, RCLike.norm_conj]; exact h.abs

lemma near_exists (p : Spacetime) {δ : ℝ} (hδ : 0 < δ) : ∃ u, Near p u δ := by
  obtain ⟨φ, h1, h2, h3⟩ := YMGap.Laplace.bumpS hδ
  refine ⟨SchwartzMap.compSubConstCLM ℂ p φ, ?_, ?_, fun v hv => h3 _ hv⟩
  · change ∫ v, φ (v - p) = 1
    rw [integral_sub_right_eq_self (fun v => φ v)]; exact h1
  · change ∫ v, ‖φ (v - p)‖ = 1
    rw [integral_sub_right_eq_self (fun v => ‖φ v‖)]; exact h2

/-- The pair of points. -/
def pr (p q : Spacetime) : Points 2 := WithLp.toLp 2 ![p, q]

lemma conc {k : Points 2 → ℂ} (hk : Continuous k) (p q : Spacetime) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ δ' ≤ δ, ∀ u w, Near p u δ' → Near q w δ' →
      ‖(∫ x : Points 2, k x * (u (x.ofLp 0) * w (x.ofLp 1))) - cc • k (pr p q)‖ ≤ ε * cc := by
  have h1 : ContinuousAt (fun y : Spacetime × Spacetime => k (pr y.1 y.2)) (p, q) := by
    refine (hk.comp ?_).continuousAt
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 ε hε
  refine ⟨δ, hδ, fun δ' hδ' u w hu hw => ?_⟩
  have hc : Continuous fun x : Points 2 => u (x.ofLp 0) * w (x.ofLp 1) :=
    (u.continuous.comp (PiLp.continuous_apply 2 _ 0)).mul (w.continuous.comp (PiLp.continuous_apply 2 _ 1))
  have hcs : HasCompactSupport fun x : Points 2 => u (x.ofLp 0) * w (x.ofLp 1) := by
    have := tensor_compact (t := ![u, w]) fun i => by
      fin_cases i
      · exact hu.compact
      · exact hw.compact
    have e : Hierarchy.tensorTest ![u, w] = fun x : Points 2 => u (x.ofLp 0) * w (x.ofLp 1) := funext fun x => by
      unfold Hierarchy.tensorTest; rw [Fin.prod_univ_two]; rfl
    rwa [e] at this
  have hi : Integrable fun x : Points 2 => u (x.ofLp 0) * w (x.ofLp 1) := hc.integrable_of_hasCompactSupport hcs
  have hi2 : Integrable fun x : Points 2 => k x * (u (x.ofLp 0) * w (x.ofLp 1)) :=
    (hk.mul hc).integrable_of_hasCompactSupport hcs.mul_left
  have e1 : cc • k (pr p q) = ∫ x : Points 2, k (pr p q) * (u (x.ofLp 0) * w (x.ofLp 1)) := by
    rw [integral_const_mul, tens ℂ, hu.one, hw.one, mul_one]
    change _ = k (pr p q) * (cc • (1 : ℂ))
    rw [mul_smul_comm, mul_one]
  have e2 : ∫ x : Points 2, ‖u (x.ofLp 0)‖ * ‖w (x.ofLp 1)‖ = cc := by
    rw [tens ℝ (fun v => ‖u v‖) fun v => ‖w v‖, hu.abs, hw.abs, mul_one]
    change cc • (1 : ℝ) = _
    rw [NNReal.smul_def, smul_eq_mul, mul_one]
  rw [e1, ← integral_sub hi2 (hi.const_mul _), ← e2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi.norm.const_mul ε).congr (Eventually.of_forall fun x => by simp [norm_mul])) (Eventually.of_forall fun x => ?_)
  rw [← sub_mul, norm_mul, norm_mul]
  by_cases hx : u (x.ofLp 0) = 0 ∨ w (x.ofLp 1) = 0
  · rcases hx with h | h <;> simp [h]
  · push Not at hx
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 := h2 (x := (x.ofLp 0, x.ofLp 1)) (by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      exact ⟨(hu.supp _ hx.1).trans_le hδ', (hw.supp _ hx.2).trans_le hδ'⟩)
    rw [dist_eq_norm] at h3
    have e3 : pr (x.ofLp 0) (x.ofLp 1) = x := by
      apply (WithLp.equiv 2 _).injective
      funext i; fin_cases i <;> rfl
    simp only [e3] at h3
    exact h3.le

/-- **A positive kernel is largest on the diagonal.** -/
theorem diag_bound {k : Points 2 → ℂ} (hk : Continuous k)
    (hpos : ∀ h : YangMills.TestFunction, HasCompactSupport (h : Spacetime → ℂ) →
      ∃ r : ℝ, 0 ≤ r ∧ ∫ x : Points 2, k x * Hierarchy.tensorTest ![conjugateTest h, h] x = r)
    {d : ℂ} {p q : Spacetime} (hp : k (pr p p) = d) (hq : k (pr q q) = d) : ‖k (pr p q)‖ ≤ d.re := by
  have key : ∀ u : ℂ, 0 ≤ (k (pr p p) + u * k (pr p q) + (starRingEnd ℂ) u * k (pr q p) + (starRingEnd ℂ) u * u * k (pr q q)).re ∧
      (k (pr p p) + u * k (pr p q) + (starRingEnd ℂ) u * k (pr q p) + (starRingEnd ℂ) u * u * k (pr q q)).im = 0 := fun u => by
    set z := k (pr p p) + u * k (pr p q) + (starRingEnd ℂ) u * k (pr q p) + (starRingEnd ℂ) u * u * k (pr q q) with hz
    have hcc : (0 : ℝ) < cc := cc_pos
    have hap : ∀ ε > 0, ∃ r : ℝ, 0 ≤ r ∧ ‖(r : ℂ) - (cc : ℝ) * z‖ ≤ ε * cc * (1 + ‖u‖) ^ 2 := fun ε hε => by
      obtain ⟨d1, h1, H1⟩ := conc hk p p hε
      obtain ⟨d2, h2, H2⟩ := conc hk p q hε
      obtain ⟨d3, h3, H3⟩ := conc hk q p hε
      obtain ⟨d4, h4, H4⟩ := conc hk q q hε
      let δ := min (min d1 d2) (min d3 d4)
      have hδ : 0 < δ := lt_min (lt_min h1 h2) (lt_min h3 h4)
      obtain ⟨a, ha⟩ := near_exists p hδ
      obtain ⟨b, hb⟩ := near_exists q hδ
      have cS : ∀ v w : YangMills.TestFunction, HasCompactSupport (v : Spacetime → ℂ) → HasCompactSupport (w : Spacetime → ℂ) →
          Integrable fun x : Points 2 => k x * (v (x.ofLp 0) * w (x.ofLp 1)) := fun v w hv hw => by
        have h5 := tensor_compact (t := ![v, w]) fun i => by
          fin_cases i
          · exact hv
          · exact hw
        have e : Hierarchy.tensorTest ![v, w] = fun x : Points 2 => v (x.ofLp 0) * w (x.ofLp 1) := funext fun x => by
          unfold Hierarchy.tensorTest; rw [Fin.prod_univ_two]; rfl
        rw [e] at h5
        exact (hk.mul ((v.continuous.comp (PiLp.continuous_apply 2 _ 0)).mul
          (w.continuous.comp (PiLp.continuous_apply 2 _ 1)))).integrable_of_hasCompactSupport h5.mul_left
      obtain ⟨r, hr, h5⟩ := hpos (a + u • b) (ha.compact.add (hb.compact.smul_left (f := fun _ => u)))
      refine ⟨r, hr, ?_⟩
      have e1 : ∫ x : Points 2, k x * Hierarchy.tensorTest ![conjugateTest (a + u • b), a + u • b] x =
          (∫ x : Points 2, k x * (conjugateTest a (x.ofLp 0) * a (x.ofLp 1))) +
          u * (∫ x : Points 2, k x * (conjugateTest a (x.ofLp 0) * b (x.ofLp 1))) +
          (starRingEnd ℂ) u * (∫ x : Points 2, k x * (conjugateTest b (x.ofLp 0) * a (x.ofLp 1))) +
          (starRingEnd ℂ) u * u * (∫ x : Points 2, k x * (conjugateTest b (x.ofLp 0) * b (x.ofLp 1))) := by
        have i1 := cS _ _ ha.conj.compact ha.compact
        have i2 := (cS _ _ ha.conj.compact hb.compact).const_mul u
        have i3 := (cS _ _ hb.conj.compact ha.compact).const_mul ((starRingEnd ℂ) u)
        have i4 := (cS _ _ hb.conj.compact hb.compact).const_mul ((starRingEnd ℂ) u * u)
        have a2 := integral_add i1 i2
        have a3 := integral_add (i1.add i2) i3
        have a4 := integral_add ((i1.add i2).add i3) i4
        simp only [Pi.add_apply] at a3 a4
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← a2, ← a3, ← a4]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Hierarchy.tensorTest, Fin.prod_univ_two]
        change k x * ((starRingEnd ℂ) (a (x.ofLp 0) + u * b (x.ofLp 0)) * (a (x.ofLp 1) + u * b (x.ofLp 1))) =
          k x * ((starRingEnd ℂ) (a (x.ofLp 0)) * a (x.ofLp 1)) + u * (k x * ((starRingEnd ℂ) (a (x.ofLp 0)) * b (x.ofLp 1))) +
          (starRingEnd ℂ) u * (k x * ((starRingEnd ℂ) (b (x.ofLp 0)) * a (x.ofLp 1))) +
          (starRingEnd ℂ) u * u * (k x * ((starRingEnd ℂ) (b (x.ofLp 0)) * b (x.ofLp 1)))
        rw [map_add, map_mul]; ring
      rw [← h5, e1]
      have g1 := H1 δ ((min_le_left _ _).trans (min_le_left _ _)) _ _ ha.conj ha
      have g2 := H2 δ ((min_le_left _ _).trans (min_le_right _ _)) _ _ ha.conj hb
      have g3 := H3 δ ((min_le_right _ _).trans (min_le_left _ _)) _ _ hb.conj ha
      have g4 := H4 δ ((min_le_right _ _).trans (min_le_right _ _)) _ _ hb.conj hb
      simp only [NNReal.smul_def, Complex.real_smul] at g1 g2 g3 g4
      generalize (∫ x : Points 2, k x * (conjugateTest a (x.ofLp 0) * a (x.ofLp 1))) = I1 at *
      generalize (∫ x : Points 2, k x * (conjugateTest a (x.ofLp 0) * b (x.ofLp 1))) = I2 at *
      generalize (∫ x : Points 2, k x * (conjugateTest b (x.ofLp 0) * a (x.ofLp 1))) = I3 at *
      generalize (∫ x : Points 2, k x * (conjugateTest b (x.ofLp 0) * b (x.ofLp 1))) = I4 at *
      have e2 : I1 + u * I2 + (starRingEnd ℂ) u * I3 + (starRingEnd ℂ) u * u * I4 - ((cc : ℝ) : ℂ) * z =
          (I1 - ((cc : ℝ) : ℂ) * k (pr p p)) + u * (I2 - ((cc : ℝ) : ℂ) * k (pr p q)) +
          (starRingEnd ℂ) u * (I3 - ((cc : ℝ) : ℂ) * k (pr q p)) + (starRingEnd ℂ) u * u * (I4 - ((cc : ℝ) : ℂ) * k (pr q q)) := by
        rw [hz]; ring
      rw [e2]
      refine (norm_add₄_le).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
      have n0 := norm_nonneg u
      nlinarith [mul_le_mul_of_nonneg_left g2 n0, mul_le_mul_of_nonneg_left g3 n0, mul_le_mul_of_nonneg_left g4 (mul_nonneg n0 n0)]
    have hP : (0 : ℝ) < cc * (1 + ‖u‖) ^ 2 := by positivity
    have hre : ∀ η > 0, -η ≤ (cc : ℝ) * z.re ∧ |(cc : ℝ) * z.im| ≤ η := fun η hη => by
      obtain ⟨r, hr, h⟩ := hap (η / (cc * (1 + ‖u‖) ^ 2)) (by positivity)
      rw [mul_assoc, div_mul_cancel₀ _ hP.ne'] at h
      have a1 := (Complex.abs_re_le_norm _).trans h
      have a2 := (Complex.abs_im_le_norm _).trans h
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, zero_sub, abs_neg] at a1 a2
      exact ⟨by linarith [(abs_le.1 a1).2], a2⟩
    constructor
    · by_contra hh
      push Not at hh
      have := (hre (-(cc * z.re) / 2) (by nlinarith)).1
      nlinarith
    · by_contra hh
      have h6 : 0 < |(cc : ℝ) * z.im| := abs_pos.2 (mul_ne_zero hcc.ne' hh)
      have := (hre (|(cc : ℝ) * z.im| / 2) (by linarith)).2
      linarith
  rw [hp, hq] at key
  set x := k (pr p q)
  set y := k (pr q p)
  have k0 := (key 0).2
  have k1 := (key 1).2
  have k2 := (key Complex.I).2
  simp at k0 k1 k2
  have e : y = (starRingEnd ℂ) x := Complex.ext (by rw [Complex.conj_re]; linarith) (by rw [Complex.conj_im]; linarith)
  by_cases hx : x = 0
  · have := (key 0).1
    rw [hx, norm_zero]; simpa using this
  · have hn : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 hx
    have hn' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h7 := (key (-(starRingEnd ℂ) x / ‖x‖)).1
    have e1 : -(starRingEnd ℂ) x / (‖x‖ : ℂ) * x = ((-‖x‖ : ℝ) : ℂ) := by
      rw [div_mul_eq_mul_div, neg_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff hn']
      push_cast; ring
    have e2 : (starRingEnd ℂ) (-(starRingEnd ℂ) x / (‖x‖ : ℂ)) * y = ((-‖x‖ : ℝ) : ℂ) := by
      rw [e, ← map_mul, e1, Complex.conj_ofReal]
    have e3 : (starRingEnd ℂ) (-(starRingEnd ℂ) x / (‖x‖ : ℂ)) * (-(starRingEnd ℂ) x / (‖x‖ : ℂ)) = 1 := by
      rw [map_div₀, map_neg, Complex.conj_conj, Complex.conj_ofReal, div_mul_div_comm, neg_mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_one_iff_eq (mul_ne_zero hn' hn')]
      push_cast; ring
    rw [e1, e2, e3, one_mul] at h7
    simp only [Complex.add_re, Complex.ofReal_re] at h7
    linarith

end Kernel

section Ray
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma move2 (hT : T.Axioms) {a : L.carrier} (hfix : ∀ x, T.poincare.onLabels (T.poincare.pureTranslation x) a = a)
    (t : Spacetime) (f : YangMills.TestFunction) :
    T.translations.operator t (T.fields.field a f T.fields.vacuum).1 = (T.fields.field a (YMGap.WardDecay.sh t f) T.fields.vacuum).1 := by
  rw [cov_field T hT t a f T.fields.vacuum T.fields.vacuum (YMGap.WardDecay.vac_trans T hT _), hfix]

variable {A : (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ}

/-- The continuation of a two-point function does not change when both points move together. -/
lemma st_inv (hT : T.Axioms) {a : L.carrier} (hfix : ∀ x, T.poincare.onLabels (T.poincare.pureTranslation x) a = a)
    (hA : Ok fun q : (Fin 2 → ℂ) × (Fin 2 → Space) => A q.1 q.2)
    (hb : ∀ height : Fin 2 → ℝ, StrictMono height → ∀ tests : Fin 2 → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points 2, A (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation ![T.adjointLabel a, a] tests)))
    (y : Spacetime) {z : Fin 2 → ℂ} (hz : z ∈ Hierarchy.orderedTube 2) (X : Fin 2 → Space) : A (fun i => z i + (time y : ℝ)) (fun i => X i + spatial y) = A z X := by
  set s : ℝ := time y with hs
  set V0 : Fin 2 → Space := fun _ => spatial y with hV0
  have hsh : ∀ z ∈ Hierarchy.orderedTube 2, (fun i => z i + (s : ℂ)) ∈ Hierarchy.orderedTube 2 := fun z hz i j hij => by
    change (z i + (s : ℂ)).im < (z j + (s : ℂ)).im
    simpa using hz hij
  have hc : ContinuousOn (fun p : (Fin 2 → ℂ) × (Fin 2 → Space) => A p.1 p.2) (Hierarchy.orderedTube 2 ×ˢ univ) := hA.sm.continuousOn
  refine uniq2 (D := fun z X => A (fun i => z i + s) (X + V0)) (D' := A) ?_ hc (fun X => ?_) hA.hol ?_ hA.gr
    (v := T.fields.vacuumExpectation ![T.adjointLabel a, a]) (fun h hh g => ?_) hb hz X
  · refine hc.comp (f := fun p : (Fin 2 → ℂ) × (Fin 2 → Space) => ((fun i => p.1 i + (s : ℂ)), p.2 + V0)) ?_ fun p hp => ⟨hsh _ hp.1, mem_univ _⟩
    exact Continuous.continuousOn (by fun_prop)
  · exact (hA.hol (X + V0)).comp (f := fun z : Fin 2 → ℂ => fun i => z i + (s : ℂ)) (Differentiable.differentiableOn (by fun_prop)) hsh
  · obtain ⟨C, K, hg⟩ := hA.gr
    refine ⟨|C| * (1 + |s| + ‖V0‖) ^ K, K, fun z δ hδ hz X => (hg _ δ hδ (fun i j hij => by simpa using hz i j hij) (X + V0)).trans ?_⟩
    have h1 : ‖fun i => z i + (s : ℂ)‖ ≤ ‖z‖ + |s| := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add_left (norm_le_pi_norm z i) _
    have h3 := norm_add_le X V0
    have h2 : (0 : ℝ) ≤ (1 + ‖fun i => z i + (s : ℂ)‖ + ‖X + V0‖) / δ := div_nonneg (by positivity) hδ.1.le
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ h2 ?_ K) (pow_nonneg h2 _) (abs_nonneg _)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hδ.1.le
    nlinarith [norm_nonneg z, norm_nonneg X, abs_nonneg s, norm_nonneg V0, mul_nonneg (abs_nonneg s) (norm_nonneg z), mul_nonneg (abs_nonneg s) (norm_nonneg X), mul_nonneg (norm_nonneg V0) (norm_nonneg z), mul_nonneg (norm_nonneg V0) (norm_nonneg X)]
  · let V : Points 2 := WithLp.toLp 2 fun _ => y
    let g' : Fin 2 → YangMills.TestFunction := fun i => YMGap.WardDecay.sh y (g i)
    have h1 := hb h hh g'
    have h2 : T.fields.vacuumExpectation ![T.adjointLabel a, a] g' = T.fields.vacuumExpectation ![T.adjointLabel a, a] g := by
      rw [vev2 T hT, vev2 T hT]
      have e : conjugateTest (g' 0) = YMGap.WardDecay.sh y (conjugateTest (g 0)) := by
        ext y
        rfl
      rw [e, ← move2 T hT hfix y (conjugateTest (g 0)), ← move2 T hT hfix y (g 1)]
      exact YMGap.WardDecay.inner_of_norm _ (T.translations.unitary _) _ _
    rw [h2] at h1
    refine h1.congr fun r => ?_
    rw [← integral_add_right_eq_self (fun x : Points 2 => A (Hierarchy.complexShift r h x) (Hierarchy.spatialPoints x) *
      Hierarchy.tensorTest g' x) V]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e1 : Hierarchy.complexShift r h (x + V) = fun i => Hierarchy.complexShift r h x i + (s : ℂ) := funext fun i => by
      have : YangMills.time ((x + V).ofLp i) = YangMills.time (x.ofLp i) + s := by
        change (x.ofLp i + y) timeAxis = _
        rfl
      simp only [Hierarchy.complexShift, this]
      push_cast; ring
    have e2 : Hierarchy.spatialPoints (x + V) = Hierarchy.spatialPoints x + V0 := rfl
    have e3 : Hierarchy.tensorTest g' (x + V) = Hierarchy.tensorTest g x := by
      unfold Hierarchy.tensorTest
      refine Finset.prod_congr rfl fun i _ => ?_
      change YMGap.WardDecay.sh y (g i) (x.ofLp i + y) = _
      rw [YMGap.WardDecay.sh_apply, add_sub_cancel_right]
    dsimp only
    rw [e1, e2, e3]

/-- **Decay on one line gives a gap.** The two points are at the same place in space. -/
theorem ray_gap (hT : T.Axioms) {a : L.carrier} (hfix : ∀ x, T.poincare.onLabels (T.poincare.pureTranslation x) a = a)
    (hA : Ok fun q : (Fin 2 → ℂ) × (Fin 2 → Space) => A q.1 q.2)
    (hb : ∀ height : Fin 2 → ℝ, StrictMono height → ∀ tests : Fin 2 → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points 2, A (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation ![T.adjointLabel a, a] tests)))
    {κ B : ℝ} (hκ : 0 < κ) {m : ℂ} (hdec : ∀ τ : ℝ, 1 ≤ τ → ‖A ![0, (τ : ℂ) * Complex.I] 0 - m‖ ≤ B * Real.exp (-(κ * τ)))
    {f : YangMills.TestFunction} (hf : HasCompactSupport (f : Spacetime → ℂ)) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < κ} (T.fields.field a f T.fields.vacuum).1 = 0 := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hdec 1 le_rfl)) (Real.exp_pos _)
  let A' : ℝ → Points 2 → ℂ := fun δ x => A (Hierarchy.complexShift δ ![0, 1] x) (Hierarchy.spatialPoints x)
  let k : ℝ → Points 2 → ℂ := fun δ x => A' δ x - A' (2 * δ) x
  have hin : ∀ δ : ℝ, 0 < δ → ![0, (δ : ℂ) * Complex.I] ∈ Hierarchy.orderedTube 2 := fun δ hδ => by
    change StrictMono fun i => ((![0, (δ : ℂ) * Complex.I] : Fin 2 → ℂ) i).im
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [Subsingleton.elim i 0]
    change (0 : ℂ).im < ((δ : ℂ) * Complex.I).im
    simpa using hδ
  have hAc : ∀ δ : ℝ, 0 < δ → Continuous (A' δ) := fun δ hδ0 => by
    rw [← continuousOn_univ]
    refine hA.sm.continuousOn.comp (f := fun x : Points 2 => (Hierarchy.complexShift δ ![0, 1] x, Hierarchy.spatialPoints x)) ?_ fun x _ => ⟨?_, mem_univ _⟩
    · have e : (fun x : Points 2 => (Hierarchy.complexShift δ ![0, 1] x, Hierarchy.spatialPoints x)) =
          fun x => ((fun i => ((tx 2 x).1 i : ℂ) + ((δ * (![0, 1] : Fin 2 → ℝ) i : ℝ) : ℂ) * Complex.I), (tx 2 x).2) := rfl
      rw [e]
      have := (tx 2).continuous
      exact Continuous.continuousOn (by fun_prop)
    · change StrictMono fun i => (Hierarchy.complexShift δ ![0, 1] x i).im
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      rw [Subsingleton.elim i 0]
      change (Hierarchy.complexShift δ ![0, 1] x 0).im < (Hierarchy.complexShift δ ![0, 1] x 1).im
      simp [Hierarchy.complexShift, hδ0]
  have hAd : ∀ δ : ℝ, 0 < δ → ∀ p : Spacetime, A' δ (pr p p) = A ![0, (δ : ℂ) * Complex.I] 0 := fun δ hδ p => by
    rw [← st_inv T hT hfix hA hb p (hin δ hδ) 0]
    change A _ _ = A _ _
    congr 1
    · funext i
      fin_cases i
      · simp [Hierarchy.complexShift, pr]
      · simp [Hierarchy.complexShift, pr]; ring
    · funext i
      fin_cases i <;> simp [Hierarchy.spatialPoints, pr]
  have h0 : ∀ v, ∀ᵐ p ∂(T.energyMomentum.diagonal v), 0 ≤ p 3 := fun v =>
    (ae_cone T hT v).mono fun p hp => (norm_nonneg (spatial p)).trans hp
  have hint : ∀ v, ∀ δ : ℝ, 0 ≤ δ → Integrable (fun p : Spacetime => Real.exp (-(δ * p 3))) (T.energyMomentum.diagonal v) := fun v δ hδ => by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [h0 v] with p hp
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith
  have hcomp : ∀ h : YangMills.TestFunction, HasCompactSupport (h : Spacetime → ℂ) →
      HasCompactSupport (Hierarchy.tensorTest ![conjugateTest h, h]) := fun h hh => tensor_compact fun i => by
    fin_cases i
    · exact hh.comp_left (g := fun z : ℂ => (starRingEnd ℂ) z) (map_zero _)
    · exact hh
  have hval : ∀ δ : ℝ, 0 < δ → ∀ h : YangMills.TestFunction, HasCompactSupport (h : Spacetime → ℂ) →
      ∫ x : Points 2, k δ x * Hierarchy.tensorTest ![conjugateTest h, h] x =
        (((∫ p : Spacetime, Real.exp (-(δ * p 3)) ∂(T.energyMomentum.diagonal (T.fields.field a h T.fields.vacuum).1)) -
          ∫ p : Spacetime, Real.exp (-(2 * δ * p 3)) ∂(T.energyMomentum.diagonal (T.fields.field a h T.fields.vacuum).1) : ℝ) : ℂ) := fun δ hδ h hh => by
    have hc := (tensor_smooth ![conjugateTest h, h]).continuous
    have i1 : ∀ δ : ℝ, 0 < δ → Integrable fun x => A' δ x * Hierarchy.tensorTest ![conjugateTest h, h] x := fun δ hδ =>
      ((hAc δ hδ).mul hc).integrable_of_hasCompactSupport (hcomp h hh).mul_left
    rw [Complex.ofReal_sub, ← smeared T hT (fun t => hfix _) hA hb hh hδ, ← smeared T hT (fun t => hfix _) hA hb hh (by positivity : 0 < 2 * δ),
      ← integral_sub (i1 δ hδ) (i1 _ (by positivity))]
    exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
  have hkb : ∀ δ : ℝ, 1 ≤ δ → ∀ x, ‖k δ x‖ ≤ 2 * B * Real.exp (-(κ * δ)) := fun δ hδ x => by
    have hδ0 : 0 < δ := by linarith
    let d : ℂ := A ![0, (δ : ℂ) * Complex.I] 0 - A ![0, ((2 * δ : ℝ) : ℂ) * Complex.I] 0
    have hd : ∀ p, k δ (pr p p) = d := fun p => by
      change A' δ _ - A' (2 * δ) _ = _
      rw [hAd δ hδ0, hAd _ (by positivity)]
    have h1 := diag_bound ((hAc δ hδ0).sub (hAc _ (by positivity : 0 < 2 * δ))) (fun h hh => ⟨_, ?_, hval δ hδ0 h hh⟩) (hd (x.ofLp 0)) (hd (x.ofLp 1))
    · have e3 : pr (x.ofLp 0) (x.ofLp 1) = x := by
        apply (WithLp.equiv 2 _).injective
        funext i; fin_cases i <;> rfl
      rw [e3] at h1
      refine h1.trans ((Complex.re_le_norm d).trans ?_)
      have a1 := hdec δ hδ
      have a2 := hdec (2 * δ) (by linarith)
      have a3 : Real.exp (-(κ * (2 * δ))) ≤ Real.exp (-(κ * δ)) := Real.exp_le_exp.2 (by nlinarith)
      have a4 := norm_sub_le (A ![0, (δ : ℂ) * Complex.I] 0 - m) (A ![0, ((2 * δ : ℝ) : ℂ) * Complex.I] 0 - m)
      rw [sub_sub_sub_cancel_right] at a4
      have a5 := mul_le_mul_of_nonneg_left a3 hB
      linarith
    · rw [sub_nonneg]
      refine integral_mono_ae (hint _ _ (by positivity)) (hint _ _ hδ0.le) ?_
      filter_upwards [h0 _] with p hp
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hδ0.le hp])
  let t : Points 2 → ℂ := Hierarchy.tensorTest ![conjugateTest f, f]
  have hti : Integrable t := (tensor_smooth _).continuous.integrable_of_hasCompactSupport (hcomp f hf)
  have ht : Measurable (time : Spacetime → ℝ) := by unfold time; fun_prop
  refine projection_zero _ ((measurableSet_lt measurable_const ht).inter (measurableSet_lt ht measurable_const)) ?_
  refine no_band2 (B := B * ∫ x, ‖t x‖) (h0 _) fun δ hδ => ?_
  have h2 := hval δ (by linarith) f hf
  have h3 : ‖∫ x : Points 2, k δ x * t x‖ ≤ ∫ x, 2 * B * Real.exp (-(κ * δ)) * ‖t x‖ :=
    norm_integral_le_of_norm_le (hti.norm.const_mul _) (Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hkb δ (by linarith) x) (norm_nonneg _))
  rw [h2, Complex.norm_real, integral_const_mul] at h3
  refine (le_abs_self _).trans (h3.trans (le_of_eq (by ring)))

end Ray

end YMGap.Ray
end

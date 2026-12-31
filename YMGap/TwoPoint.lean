import YMGap.Definitions
import YMGap.Support
import YMGap.MeanZero
import YMGap.WardDecay
import YMGap.DimGap

section
open OpenAI YangMills
open MeasureTheory Set Filter Metric SchwartzMap ContDiff
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace YMGap.TwoPoint

section Half

/-- Phragmén–Lindelöf in the upper half plane: decay along the imaginary axis spreads to all directions, up to a
power of the distance. -/
lemma half_decay {u : ℂ → ℂ} {κ A0 A1 : ℝ} {K : ℕ} (hκ : 0 ≤ κ) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    (hd : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ u ζ) (h0 : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖u ζ‖ ≤ A0 * (1 + ‖ζ‖) ^ K)
    (h1 : ∀ τ : ℝ, 0 ≤ τ → ‖u (τ * Complex.I)‖ ≤ A1 * Real.exp (-(κ * τ))) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ‖u ζ‖ ≤ (A0 * 2 ^ K + A1) * ‖ζ + Complex.I‖ ^ K * Real.exp (-(κ * ζ.im)) := by
  let f : ℂ → ℂ := fun ζ => u ζ * Complex.exp (-(Complex.I * κ * ζ)) / (ζ + Complex.I) ^ K
  have n1 : ∀ ζ : ℂ, 0 ≤ ζ.im → 1 ≤ ‖ζ + Complex.I‖ := fun ζ h => by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.add_im, Complex.I_im]
    exact le_trans (by linarith) (le_abs_self _)
  have n2 : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖ζ‖ ≤ ‖ζ + Complex.I‖ := fun ζ h => by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  have ne : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ + Complex.I ≠ 0 := fun ζ h => norm_pos_iff.1 (one_pos.trans_le (n1 ζ h))
  have hn : ∀ ζ : ℂ, ‖f ζ‖ = ‖u ζ‖ * Real.exp (κ * ζ.im) / ‖ζ + Complex.I‖ ^ K := fun ζ => by
    simp only [f]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_exp]
    congr 3
    simp
  have hdf : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ f ζ := fun ζ h =>
    ((hd ζ h).mul (by fun_prop)).div (by fun_prop) (pow_ne_zero _ (ne ζ h))
  have hO : ∀ S : Set ℂ, (∀ z ∈ S, 0 ≤ z.im) → ∃ c < (2 : ℝ), ∃ B,
      f =O[Bornology.cobounded ℂ ⊓ 𝓟 S] fun z => Real.exp (B * ‖z‖ ^ c) := fun S hS => by
    refine ⟨1, by norm_num, K + κ, Asymptotics.IsBigO.of_bound A0 ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self S)] with z hz
    have hz' := hS z hz
    rw [hn, Real.rpow_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (div_le_self (by positivity) (one_le_pow₀ (n1 z hz'))).trans ?_
    have e1 : (1 + ‖z‖) ^ K ≤ Real.exp (K * ‖z‖) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖z‖]) K
    have e2 : Real.exp (κ * z.im) ≤ Real.exp (κ * ‖z‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm z)) hκ)
    calc _ ≤ A0 * Real.exp (K * ‖z‖) * Real.exp (κ * ‖z‖) :=
          mul_le_mul ((h0 z hz').trans (mul_le_mul_of_nonneg_left e1 hA0)) e2 (Real.exp_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add, add_mul]
  have hre : ∀ x : ℝ, ‖f x‖ ≤ A0 * 2 ^ K + A1 := fun x => by
    have hx : (0 : ℝ) ≤ (x : ℂ).im := by simp
    rw [hn, div_le_iff₀ (pow_pos (one_pos.trans_le (n1 _ hx)) K)]
    simp only [Complex.ofReal_im, mul_zero, Real.exp_zero, mul_one]
    have e1 : (1 + ‖(x : ℂ)‖) ^ K ≤ (2 * ‖(x : ℂ) + Complex.I‖) ^ K :=
      pow_le_pow_left₀ (by positivity) (by linarith [n1 _ hx, n2 _ hx]) K
    have h2 := (h0 x hx).trans (mul_le_mul_of_nonneg_left e1 hA0)
    rw [mul_pow, ← mul_assoc] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have him : ∀ x : ℝ, 0 ≤ x → ‖f (x * Complex.I)‖ ≤ A0 * 2 ^ K + A1 := fun x hx => by
    have hx' : (0 : ℝ) ≤ ((x : ℂ) * Complex.I).im := by simpa using hx
    rw [hn]
    refine (div_le_self (by positivity) (one_le_pow₀ (n1 _ hx'))).trans ?_
    have e1 : ((x : ℂ) * Complex.I).im = x := by simp
    rw [e1]
    calc _ ≤ A1 * Real.exp (-(κ * x)) * Real.exp (κ * x) := mul_le_mul_of_nonneg_right (h1 x hx) (Real.exp_nonneg _)
      _ = A1 := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have key : ‖f ζ‖ ≤ A0 * 2 ^ K + A1 := by
    rcases le_total 0 ζ.re with h | h
    · refine PhragmenLindelof.quadrant_I (DifferentiableOn.diffContOnCl fun z hz => (hdf z ?_).differentiableWithinAt)
        (hO _ fun z hz => le_of_lt hz.2) (fun x _ => hre x) him h hζ
      exact closure_minimal (fun w hw => le_of_lt hw.2) (isClosed_le continuous_const Complex.continuous_im) hz
    · refine PhragmenLindelof.quadrant_II (DifferentiableOn.diffContOnCl fun z hz => (hdf z ?_).differentiableWithinAt)
        (hO _ fun z hz => le_of_lt hz.2) (fun x _ => hre x) him h hζ
      exact closure_minimal (fun w hw => le_of_lt hw.2) (isClosed_le continuous_const Complex.continuous_im) hz
  rw [hn, div_le_iff₀ (pow_pos (one_pos.trans_le (n1 _ hζ)) K)] at key
  have e : ‖u ζ‖ = ‖u ζ‖ * Real.exp (κ * ζ.im) * Real.exp (-(κ * ζ.im)) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [e]
  exact mul_le_mul_of_nonneg_right key (Real.exp_nonneg _)

/-- A Laplace transform which tends to a constant at an exponential rate comes from a measure without mass in a band. -/
lemma no_band {μ : Measure Spacetime} [IsFiniteMeasure μ] (h0 : ∀ᵐ p ∂μ, 0 ≤ p 3) {κ B : ℝ} (hκ : 0 ≤ κ) {m : ℂ}
    (h : ∀ δ : ℝ, 2 ≤ δ → ‖((∫ p : Spacetime, Real.exp (-(δ * p 3)) ∂μ : ℝ) : ℂ) - m‖ ≤ B * Real.exp (-(κ * δ))) :
    μ {p | 0 < p 3 ∧ p 3 < κ} = 0 := by
  have hm : Measurable fun p : Spacetime => p 3 := by fun_prop
  have hint : ∀ δ : ℝ, 0 ≤ δ → Integrable (fun p : Spacetime => Real.exp (-(δ * p 3))) μ := fun δ hδ => by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [h0] with p hp
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith
  have hB : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans (h 2 le_rfl)
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have key : ∀ n : ℕ, μ {p | 1 / ((n : ℝ) + 1) ≤ p 3 ∧ p 3 ≤ κ - 1 / ((n : ℝ) + 1)} = 0 := fun n => by
    let η : ℝ := 1 / ((n : ℝ) + 1)
    have hη : 0 < η := by positivity
    let S : Set Spacetime := {p | η ≤ p 3 ∧ p 3 ≤ κ - η}
    have hS : MeasurableSet S := (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
    let c : ℝ := 1 - Real.exp (-(2 * η))
    have hc : 0 < c := by simp only [c]; rw [sub_pos, Real.exp_lt_one_iff]; linarith
    have h1 : ∀ δ : ℝ, 2 ≤ δ → c * μ.real S ≤ 2 * B * Real.exp (-(η * δ)) := fun δ hδ => by
      have hδ0 : 0 ≤ δ := by linarith
      have e1 : (∫ p : Spacetime, Real.exp (-(δ * p 3)) ∂μ) - ∫ p : Spacetime, Real.exp (-(2 * δ * p 3)) ∂μ ≤ 2 * B * Real.exp (-(κ * δ)) := by
        have a1 := h δ hδ
        have a2 := h (2 * δ) (by linarith)
        have a3 : Real.exp (-(κ * (2 * δ))) ≤ Real.exp (-(κ * δ)) := Real.exp_le_exp.2 (by nlinarith)
        have a4 := norm_sub_le (((∫ p : Spacetime, Real.exp (-(δ * p 3)) ∂μ : ℝ) : ℂ) - m) (((∫ p : Spacetime, Real.exp (-(2 * δ * p 3)) ∂μ : ℝ) : ℂ) - m)
        rw [sub_sub_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real] at a4
        have a5 := mul_le_mul_of_nonneg_left a3 hB
        exact (le_abs_self _).trans (a4.trans (by linarith))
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

end Half

end YMGap.TwoPoint

end
end

section
open OpenAI YangMills
open MeasureTheory Set Filter Metric SchwartzMap ContDiff
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace YMGap.TwoPoint

open YMGap.MeanZero YMGap.Support

open YMGap.WardDecay (tpt cov_field)

section Two

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma vev2 (hT : T.Axioms) (a : L.carrier) (g : Fin 2 → YangMills.TestFunction) :
    T.fields.vacuumExpectation ![T.adjointLabel a, a] g =
      inner ℂ (T.fields.field a (conjugateTest (g 0)) T.fields.vacuum).1 (T.fields.field a (g 1) T.fields.vacuum).1 := by
  unfold FieldSystem.vacuumExpectation
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  change inner ℂ T.fields.vacuum.1 (T.fields.field (T.adjointLabel a) (g 0) (T.fields.field a (g 1) T.fields.vacuum)).1 = _
  rw [hT.w1.adjoint a (conjugateTest (g 0)) T.fields.vacuum (T.fields.field a (g 1) T.fields.vacuum), YMGap.MeanZero.conj_conj]

lemma move (hT : T.Axioms) {a : L.carrier} (hfix : ∀ t : ℝ, T.poincare.onLabels (T.poincare.pureTranslation (tpt t)) a = a)
    (t : ℝ) (f : YangMills.TestFunction) :
    T.translations.operator (tpt t) (T.fields.field a f T.fields.vacuum).1 = (T.fields.field a (YMGap.WardDecay.sh (tpt t) f) T.fields.vacuum).1 := by
  rw [cov_field T hT (tpt t) a f T.fields.vacuum T.fields.vacuum (YMGap.WardDecay.vac_trans T hT _), hfix]

variable {A : (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ}

/-- The continuation of a two-point function does not change when both times move together. -/
lemma time_inv (hT : T.Axioms) {a : L.carrier} (hfix : ∀ t : ℝ, T.poincare.onLabels (T.poincare.pureTranslation (tpt t)) a = a)
    (hA : Ok fun q : (Fin 2 → ℂ) × (Fin 2 → Space) => A q.1 q.2)
    (hb : ∀ height : Fin 2 → ℝ, StrictMono height → ∀ tests : Fin 2 → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points 2, A (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation ![T.adjointLabel a, a] tests)))
    (s : ℝ) {z : Fin 2 → ℂ} (hz : z ∈ Hierarchy.orderedTube 2) (X : Fin 2 → Space) : A (fun i => z i + s) X = A z X := by
  have hsh : ∀ z ∈ Hierarchy.orderedTube 2, (fun i => z i + (s : ℂ)) ∈ Hierarchy.orderedTube 2 := fun z hz i j hij => by
    change (z i + (s : ℂ)).im < (z j + (s : ℂ)).im
    simpa using hz hij
  have hc : ContinuousOn (fun p : (Fin 2 → ℂ) × (Fin 2 → Space) => A p.1 p.2) (Hierarchy.orderedTube 2 ×ˢ univ) := hA.sm.continuousOn
  refine uniq2 (D := fun z X => A (fun i => z i + s) X) (D' := A) ?_ hc (fun X => ?_) hA.hol ?_ hA.gr
    (v := T.fields.vacuumExpectation ![T.adjointLabel a, a]) (fun h hh g => ?_) hb hz X
  · refine hc.comp (f := fun p : (Fin 2 → ℂ) × (Fin 2 → Space) => ((fun i => p.1 i + (s : ℂ)), p.2)) ?_ fun p hp => ⟨hsh _ hp.1, mem_univ _⟩
    exact Continuous.continuousOn (by fun_prop)
  · exact (hA.hol X).comp (f := fun z : Fin 2 → ℂ => fun i => z i + (s : ℂ)) (Differentiable.differentiableOn (by fun_prop)) hsh
  · obtain ⟨C, K, hg⟩ := hA.gr
    refine ⟨|C| * (1 + |s|) ^ K, K, fun z δ hδ hz X => (hg _ δ hδ (fun i j hij => by simpa using hz i j hij) X).trans ?_⟩
    have h1 : ‖fun i => z i + (s : ℂ)‖ ≤ ‖z‖ + |s| := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add_left (norm_le_pi_norm z i) _
    have h2 : (0 : ℝ) ≤ (1 + ‖fun i => z i + (s : ℂ)‖ + ‖X‖) / δ := div_nonneg (by positivity) hδ.1.le
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ h2 ?_ K) (pow_nonneg h2 _) (abs_nonneg _)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hδ.1.le
    nlinarith [norm_nonneg z, norm_nonneg X, abs_nonneg s]
  · let V : Points 2 := WithLp.toLp 2 fun _ => tpt s
    let g' : Fin 2 → YangMills.TestFunction := fun i => YMGap.WardDecay.sh (tpt s) (g i)
    have h1 := hb h hh g'
    have h2 : T.fields.vacuumExpectation ![T.adjointLabel a, a] g' = T.fields.vacuumExpectation ![T.adjointLabel a, a] g := by
      rw [vev2 T hT, vev2 T hT]
      have e : conjugateTest (g' 0) = YMGap.WardDecay.sh (tpt s) (conjugateTest (g 0)) := by
        ext y
        rfl
      rw [e, ← move T hT hfix s (conjugateTest (g 0)), ← move T hT hfix s (g 1)]
      exact YMGap.WardDecay.inner_of_norm _ (T.translations.unitary _) _ _
    rw [h2] at h1
    refine h1.congr fun r => ?_
    rw [← integral_add_right_eq_self (fun x : Points 2 => A (Hierarchy.complexShift r h x) (Hierarchy.spatialPoints x) *
      Hierarchy.tensorTest g' x) V]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e1 : Hierarchy.complexShift r h (x + V) = fun i => Hierarchy.complexShift r h x i + (s : ℂ) := funext fun i => by
      have : YangMills.time ((x + V).ofLp i) = YangMills.time (x.ofLp i) + s := by
        change (x.ofLp i + tpt s) timeAxis = _
        simp [YangMills.time, tpt, timeAxis]
      simp only [Hierarchy.complexShift, this]
      push_cast; ring
    have e2 : Hierarchy.spatialPoints (x + V) = Hierarchy.spatialPoints x := funext fun i => by
      ext j
      change (x.ofLp i + tpt s) j.castSucc = x.ofLp i j.castSucc
      have : (j.castSucc : Axis) ≠ 3 := (Fin.castSucc_lt_last j).ne
      simp [tpt, this]
    have e3 : Hierarchy.tensorTest g' (x + V) = Hierarchy.tensorTest g x := by
      unfold Hierarchy.tensorTest
      refine Finset.prod_congr rfl fun i _ => ?_
      change YMGap.WardDecay.sh (tpt s) (g i) (x.ofLp i + tpt s) = _
      rw [YMGap.WardDecay.sh_apply, add_sub_cancel_right]
    dsimp only
    rw [e1, e2, e3]

/-- The spectral transform of a vector: continuous up to the real line, holomorphic above it. -/
lemma spec (hT : T.Axioms) (u : H.carrier) :
    let F : ℂ → ℂ := fun z => ∫ p, 1 * eeq (p 3) z ∂(T.energyMomentum.diagonal u)
    DifferentiableOn ℂ F {w | 0 < w.im} ∧ ContinuousOn F {w | 0 ≤ w.im} ∧
      (∀ t : ℝ, F t = inner ℂ u (T.translations.operator (tpt t) u)) ∧
      ∀ δ : ℝ, F (δ * Complex.I) = ((∫ p : Spacetime, Real.exp (-(δ * p 3)) ∂(T.energyMomentum.diagonal u) : ℝ) : ℂ) := by
  intro F
  have h0 : ∀ᵐ p ∂(T.energyMomentum.diagonal u), 0 ≤ p 3 := (YMGap.MeanZero.ae_cone T hT u).mono fun p hp => (norm_nonneg (spatial p)).trans hp
  have hs : Measurable fun p : Spacetime => p 3 := by fun_prop
  have hUo : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  let Θ : ℂ → ℂ := fun z => ∫ p, 1 * gg (p 3) z ∂(T.energyMomentum.diagonal u)
  have hΘ : ∀ z : ℂ, 0 < z.im → HasDerivAt Θ (F z) z := fun z hz =>
    (PP_deriv (ν := T.energyMomentum.diagonal u) hs h0 (h := fun _ => 1) measurable_const (fun _ => by simp) hz.le).hasDerivAt
      (mem_of_superset (hUo.mem_nhds hz) fun w hw => (show 0 < w.im from hw).le)
  refine ⟨?_, ?_, fun t => ?_, fun δ => ?_⟩
  · have h1 : DifferentiableOn ℂ Θ {w | 0 < w.im} := fun z hz => (hΘ z hz).differentiableAt.differentiableWithinAt
    exact (h1.deriv hUo).congr fun z hz => (hΘ z hz).deriv.symm
  · refine continuousOn_of_dominated (bound := fun _ => 1) (fun z _ => (measurable_const.mul (eeq_meas hs z)).aestronglyMeasurable)
      (fun z hz => ?_) (integrable_const _) (Eventually.of_forall fun p => Continuous.continuousOn (by unfold eeq; fun_prop))
    filter_upwards [h0] with p hp
    rw [one_mul, eeq_norm, Real.exp_le_one_iff]
    have : 0 ≤ z.im * p 3 := mul_nonneg hz hp
    linarith
  · rw [← hT.w0.spectralRepresentation, charFun_apply]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [show tpt t = ax t from rfl, ax_inner, eeq, one_mul]
    congr 1; push_cast; ring
  · rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [one_mul, eeq, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (δ : ℂ) * (p 3 : ℂ) * Complex.I_mul_I

/-- **The smeared continuation is the Laplace transform of the energy.** -/
lemma smeared (hT : T.Axioms) {a : L.carrier} (hfix : ∀ t : ℝ, T.poincare.onLabels (T.poincare.pureTranslation (tpt t)) a = a)
    (hA : Ok fun q : (Fin 2 → ℂ) × (Fin 2 → Space) => A q.1 q.2)
    (hb : ∀ height : Fin 2 → ℝ, StrictMono height → ∀ tests : Fin 2 → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points 2, A (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation ![T.adjointLabel a, a] tests)))
    {f : YangMills.TestFunction} (hf : HasCompactSupport (f : Spacetime → ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : Points 2, A (Hierarchy.complexShift δ ![0, 1] x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest ![conjugateTest f, f] x =
      ((∫ p : Spacetime, Real.exp (-(δ * p 3)) ∂(T.energyMomentum.diagonal (T.fields.field a f T.fields.vacuum).1) : ℝ) : ℂ) := by
  obtain ⟨F1, F2, F3, F4⟩ := spec T hT (T.fields.field a f T.fields.vacuum).1
  set F : ℂ → ℂ := fun z => ∫ p, 1 * eeq (p 3) z ∂(T.energyMomentum.diagonal (T.fields.field a f T.fields.vacuum).1) with hF
  let h : Fin 2 → ℝ := ![0, 1]
  have hh : StrictMono h := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [Subsingleton.elim i 0]
    change (0 : ℝ) < 1
    norm_num
  let κ : Fin 2 → ℂ := fun i => (h i : ℂ)
  let g : Fin 2 → YangMills.TestFunction := ![conjugateTest f, f]
  have hgc : ∀ i, HasCompactSupport (g i : Spacetime → ℂ) := fun i => by
    fin_cases i
    · exact hf.comp_left (g := fun z : ℂ => (starRingEnd ℂ) z) (map_zero _)
    · exact hf
  have hTst : ∀ g : Fin 2 → YangMills.TestFunction, (∀ i, HasCompactSupport (g i : Spacetime → ℂ)) → Tst (Hierarchy.tensorTest g) :=
    fun g hg => ⟨YMGap.MeanZero.tensor_smooth g, YMGap.MeanZero.tensor_compact hg⟩
  let q : ℂ → ℂ := fun w => Sm (tl 2) (fun q : (Fin 2 → ℂ) × (Fin 2 → Space) => A q.1 q.2) (w • κ) (cst (Hierarchy.tensorTest g)) 0
  have hUo : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : ∀ w : ℂ, 0 < w.im → w • κ ∈ Hierarchy.orderedTube 2 := fun w hw i j hij => by
    change (w * (h i : ℂ)).im < (w * (h j : ℂ)).im
    rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal]
    exact mul_lt_mul_of_pos_left (hh hij) hw
  have hq : DifferentiableOn ℂ q {w | 0 < w.im} := fun w hw => by
    refine DifferentiableAt.differentiableWithinAt ?_
    have := Sm_deriv (geo 2) hA (hTst g hgc).cls (p := 0) (by constructor <;> norm_num) 0 κ (w := w) (by rw [zero_add]; exact hmem w hw)
    simp only [zero_add] at this
    exact this.differentiableAt
  have hH : tl 2 (Tv 1) = tm κ := by
    rw [tl_Tv]
    congr 1
    funext i
    fin_cases i <;> simp [κ, h]
  have hedge : ∀ s : ℝ, Tendsto q (𝓝[{w | 0 < w.im}] (s : ℂ)) (𝓝 (F s)) := fun s => by
    obtain ⟨m1, T1⟩ := edgeT (geo 2) hA (hTst g hgc).cls hh s (Complex.ofReal_im s)
    have hv : Tendsto (fun r : ℝ => (s : ℂ) + r * Complex.I) (𝓝[>] 0) (𝓝[{w | 0 < w.im}] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => (s : ℂ) + r * Complex.I := by fun_prop
        have h1 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    let g' : Fin 2 → YangMills.TestFunction := ![conjugateTest f, YMGap.WardDecay.sh (tpt s) f]
    have e1 : (fun x : Points 2 => Hierarchy.tensorTest g (x - s • Tv 1)) = Hierarchy.tensorTest g' := funext fun x => by
      unfold Hierarchy.tensorTest
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      have a0 : (x - s • Tv (n := 2) 1).ofLp 0 = x.ofLp 0 := by
        have h1 : (Tv (n := 2) 1).ofLp 0 = 0 := by simp [Tv]
        change x.ofLp 0 - s • (Tv (n := 2) 1).ofLp 0 = _
        rw [h1, smul_zero, sub_zero]
      have a1 : (x - s • Tv (n := 2) 1).ofLp 1 = x.ofLp 1 - tpt s := by
        have h1 : (Tv (n := 2) 1).ofLp 1 = EuclideanSpace.single timeAxis (1 : ℝ) := by simp [Tv]
        have h2 : s • (EuclideanSpace.single timeAxis (1 : ℝ) : Spacetime) = tpt s := by
          ext i
          by_cases h : i = 3
          · subst h; simp [tpt, timeAxis]
          · have h' : i ≠ timeAxis := h
            simp [tpt, h, h']
        change x.ofLp 1 - s • (Tv (n := 2) 1).ofLp 1 = _
        rw [h1, h2]
      rw [a0, a1]
      rfl
    have T2 := hb h hh g'
    have e2 : T.fields.vacuumExpectation ![T.adjointLabel a, a] g' = F s := by
      rw [vev2 T hT, F3, move T hT hfix]
      change inner ℂ (T.fields.field a (conjugateTest (conjugateTest f)) T.fields.vacuum).1 _ = _
      rw [YMGap.MeanZero.conj_conj]
      rfl
    rw [e2] at T2
    have T4 : Tendsto (q ∘ fun r : ℝ => (s : ℂ) + r * Complex.I) (𝓝[>] 0) (𝓝 (F s)) := by
      refine T2.congr fun r => ?_
      have e3 : ((s : ℂ) + r * Complex.I) • κ = (r * Complex.I) • κ + (s : ℂ) • κ := by rw [add_smul, add_comm]
      change _ = Sm (tl 2) (fun q : (Fin 2 → ℂ) × (Fin 2 → Space) => A q.1 q.2) (((s : ℂ) + r * Complex.I) • κ) (cst (Hierarchy.tensorTest g)) 0
      rw [e3, Sm_shift _ κ (Tv 1) hH s, e1]
      exact (Sm_vev A r h g').symm
    have T5 : Tendsto q (𝓝[{w | 0 < w.im}] (s : ℂ)) (𝓝 m1) := T1
    rw [tendsto_nhds_unique (T1.comp hv) T4] at T5
    exact T5
  have h1 := zero_above (g := fun w => q w - F w) hδ (U := {w | 0 < w.im}) (fun w hw _ => hw) (hq.sub F1) hUo fun w hw _ => by
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, w = s := ⟨w.re, Complex.ext rfl hw⟩
    have h2 : Tendsto F (𝓝[{w | 0 < w.im}] (s : ℂ)) (𝓝 (F s)) :=
      (F2 (s : ℂ) (by simp)).mono fun w hw => (show 0 < w.im from hw).le
    have := (hedge s).sub h2
    rwa [sub_self] at this
  have h2 := sub_eq_zero.1 h1
  rw [F4] at h2
  rw [← h2]
  exact (Sm_vev A δ h g).symm

/-- **Decay of the two-point function in Euclidean time gives a gap.** -/
theorem two_gap (hT : T.Axioms) {a : L.carrier} (hfix : ∀ t : ℝ, T.poincare.onLabels (T.poincare.pureTranslation (tpt t)) a = a)
    (hA : Ok fun q : (Fin 2 → ℂ) × (Fin 2 → Space) => A q.1 q.2)
    (hb : ∀ height : Fin 2 → ℝ, StrictMono height → ∀ tests : Fin 2 → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points 2, A (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation ![T.adjointLabel a, a] tests)))
    {κ : ℝ} (hκ : 0 < κ) {m : ℂ} (hdec : ∀ R : ℝ, ∃ M : ℝ, ∀ τ : ℝ, 1 ≤ τ → ∀ X : Fin 2 → Space, ‖X‖ ≤ R →
      ‖A ![0, (τ : ℂ) * Complex.I] X - m‖ ≤ M * Real.exp (-(κ * τ)))
    {f : YangMills.TestFunction} (hf : HasCompactSupport (f : Spacetime → ℂ)) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < κ / 2} (T.fields.field a f T.fields.vacuum).1 = 0 := by
  let t : Points 2 → ℂ := Hierarchy.tensorTest ![conjugateTest f, f]
  have htc : HasCompactSupport t := YMGap.MeanZero.tensor_compact fun i => by
    fin_cases i
    · exact hf.comp_left (g := fun z : ℂ => (starRingEnd ℂ) z) (map_zero _)
    · exact hf
  have htC : Continuous t := (YMGap.MeanZero.tensor_smooth _).continuous
  have hti : Integrable t := htC.integrable_of_hasCompactSupport htc
  obtain ⟨R0, hR0⟩ := htc.isBounded.subset_closedBall 0
  let R := |R0|
  have hR : ∀ x, t x ≠ 0 → ‖x‖ ≤ R := fun x hx => by
    have h1 := hR0 (subset_tsupport _ hx)
    rw [mem_closedBall_zero_iff] at h1
    exact h1.trans (le_abs_self _)
  obtain ⟨M, hM⟩ := hdec R
  obtain ⟨C, K, hg⟩ := hA.gr
  let A0 : ℝ := |C| * (2 + R) ^ K + ‖m‖
  have hR' : 0 ≤ R := abs_nonneg _
  have hA0 : 0 ≤ A0 := by positivity
  have hin : ∀ ζ : ℂ, 0 ≤ ζ.im → (![0, ζ + Complex.I] : Fin 2 → ℂ) ∈ Hierarchy.orderedTube 2 := fun ζ hζ => by
    change StrictMono fun i => ((![0, ζ + Complex.I] : Fin 2 → ℂ) i).im
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [Subsingleton.elim i 0]
    change (0 : ℂ).im < (ζ + Complex.I).im
    simp; linarith
  have hB : ∀ X : Fin 2 → Space, ‖X‖ ≤ R → ∀ ζ : ℂ, 0 ≤ ζ.im →
      ‖A ![0, ζ + Complex.I] X - m‖ ≤ (A0 * 2 ^ K + |M|) * ‖ζ + Complex.I‖ ^ K * Real.exp (-(κ * ζ.im)) := fun X hX ζ hζ => by
    refine half_decay (u := fun ζ => A ![0, ζ + Complex.I] X - m) hκ.le hA0 (abs_nonneg M) (fun ζ hζ => ?_) (fun ζ hζ => ?_) (fun τ hτ => ?_) hζ
    · refine DifferentiableAt.sub_const ?_ m
      have h1 : DifferentiableAt ℂ (fun z => A z X) ![0, ζ + Complex.I] := (hA.hol X).differentiableAt ((tubeO 2).mem_nhds (hin ζ hζ))
      refine h1.comp ζ (f := fun ζ : ℂ => (![0, ζ + Complex.I] : Fin 2 → ℂ)) ?_
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact differentiableAt_const _
      · exact differentiableAt_id.add_const _
    · have h1 := hg ![0, ζ + Complex.I] 1 ⟨one_pos, le_rfl⟩ (fun i j hij => by
        have hi : i = 0 := by omega
        have hj : j = 1 := by omega
        subst hi; subst hj
        change (1 : ℝ) ≤ (ζ + Complex.I).im - (0 : ℂ).im
        simp; linarith) X
      have h2 : ‖(![0, ζ + Complex.I] : Fin 2 → ℂ)‖ ≤ ‖ζ‖ + 1 := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        fin_cases i
        · change ‖(0 : ℂ)‖ ≤ _
          rw [norm_zero]; positivity
        · refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_I]
      rw [div_one] at h1
      have h3 : (1 + ‖(![0, ζ + Complex.I] : Fin 2 → ℂ)‖ + ‖X‖) ^ K ≤ ((2 + R) * (1 + ‖ζ‖)) ^ K :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg ζ]) K
      have h4 : (1 : ℝ) ≤ (1 + ‖ζ‖) ^ K := one_le_pow₀ (by linarith [norm_nonneg ζ])
      rw [mul_pow] at h3
      refine (norm_sub_le _ _).trans ?_
      have h5 := h1.trans (mul_le_mul (le_abs_self C) h3 (by positivity) (abs_nonneg C))
      have h6 := mul_le_mul_of_nonneg_left h4 (norm_nonneg m)
      simp only [A0]
      nlinarith
    · have h1 := hM (τ + 1) (by linarith) X hX
      have e : ((τ : ℂ) * Complex.I + Complex.I) = ((τ + 1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e]
      refine h1.trans (mul_le_mul (le_abs_self M) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_nonneg _) (abs_nonneg _))
  obtain ⟨E, hE0, hE⟩ := expo K (half_pos hκ)
  let Q : ℝ := (A0 * 2 ^ K + |M|) * (2 * R + 1) ^ K * Real.exp κ * E
  have hpt : ∀ δ : ℝ, 2 ≤ δ → ∀ x : Points 2, ‖(A (Hierarchy.complexShift δ ![0, 1] x) (Hierarchy.spatialPoints x) - m) * t x‖ ≤
      Q * Real.exp (-(κ / 2 * δ)) * ‖t x‖ := fun δ hδ x => by
    rw [norm_mul]
    by_cases hx : t x = 0
    · rw [hx, norm_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hxR := hR x hx
    have hxi : ∀ i, ‖x.ofLp i‖ ≤ R := fun i => (PiLp.norm_apply_le x i).trans hxR
    have hti : ∀ i, |time (x.ofLp i)| ≤ R := fun i => by
      have := PiLp.norm_apply_le (x.ofLp i) timeAxis
      rw [Real.norm_eq_abs] at this
      exact this.trans (hxi i)
    have hX : ‖Hierarchy.spatialPoints x‖ ≤ R := (pi_norm_le_iff_of_nonneg hR').2 fun i => by
      refine le_trans ?_ (hxi i)
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [st_norm (x.ofLp i)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    let ζ : ℂ := ((time (x.ofLp 1) - time (x.ofLp 0) : ℝ) : ℂ) + ((δ - 1 : ℝ) : ℂ) * Complex.I
    have hζ : ζ.im = δ - 1 := by simp [ζ]
    have e1 : A (Hierarchy.complexShift δ ![0, 1] x) (Hierarchy.spatialPoints x) = A ![0, ζ + Complex.I] (Hierarchy.spatialPoints x) := by
      rw [← time_inv T hT hfix hA hb (time (x.ofLp 0)) (hin ζ (by rw [hζ]; linarith)) (Hierarchy.spatialPoints x)]
      congr 1
      funext i
      fin_cases i
      · simp [Hierarchy.complexShift]
      · simp only [Hierarchy.complexShift, ζ]
        simp
        ring
    rw [e1]
    refine (hB _ hX ζ (by rw [hζ]; linarith)).trans ?_
    have h1 : ‖ζ + Complex.I‖ ≤ (2 * R + 1) * (1 + δ) := by
      have e2 : ζ + Complex.I = ((time (x.ofLp 1) - time (x.ofLp 0) : ℝ) : ℂ) + (δ : ℂ) * Complex.I := by simp only [ζ]; push_cast; ring
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
      have := (abs_sub (time (x.ofLp 1)) (time (x.ofLp 0))).trans (add_le_add (hti 1) (hti 0))
      nlinarith
    have h2 := hE δ (by linarith)
    have h3 : ‖ζ + Complex.I‖ ^ K ≤ (2 * R + 1) ^ K * (1 + δ) ^ K := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 K
    have e3 : Real.exp (-(κ * ζ.im)) = Real.exp κ * Real.exp (-(κ / 2 * δ)) * Real.exp (-(κ / 2 * δ)) := by
      rw [hζ, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e3]
    have hP : 0 ≤ A0 * 2 ^ K + |M| := by positivity
    calc _ ≤ (A0 * 2 ^ K + |M|) * ((2 * R + 1) ^ K * (1 + δ) ^ K) * (Real.exp κ * Real.exp (-(κ / 2 * δ)) * Real.exp (-(κ / 2 * δ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hP) (by positivity)
      _ = (A0 * 2 ^ K + |M|) * (2 * R + 1) ^ K * Real.exp κ * ((1 + δ) ^ K * Real.exp (-(κ / 2 * δ))) * Real.exp (-(κ / 2 * δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (Real.exp_nonneg _)
  have hmain : ∀ δ : ℝ, 2 ≤ δ → ‖((∫ p : Spacetime, Real.exp (-(δ * p 3)) ∂(T.energyMomentum.diagonal (T.fields.field a f T.fields.vacuum).1) : ℝ) : ℂ) -
      m * ∫ x, t x‖ ≤ Q * (∫ x, ‖t x‖) * Real.exp (-(κ / 2 * δ)) := fun δ hδ => by
    have hδ0 : 0 < δ := by linarith
    have hAc : Continuous fun x : Points 2 => A (Hierarchy.complexShift δ ![0, 1] x) (Hierarchy.spatialPoints x) := by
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
    have hi1 : Integrable fun x => A (Hierarchy.complexShift δ ![0, 1] x) (Hierarchy.spatialPoints x) * t x :=
      (hAc.mul htC).integrable_of_hasCompactSupport htc.mul_left
    rw [← smeared T hT hfix hA hb hf hδ0, ← integral_const_mul, ← integral_sub hi1 (hti.const_mul m)]
    refine (norm_integral_le_of_norm_le (hti.norm.const_mul (Q * Real.exp (-(κ / 2 * δ)))) (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
    · have := hpt δ hδ x
      rwa [sub_mul] at this
    · rw [integral_const_mul]; ring
  have ht : Measurable (time : Spacetime → ℝ) := by unfold time; fun_prop
  refine YMGap.MeanZero.projection_zero _ ((measurableSet_lt measurable_const ht).inter (measurableSet_lt ht measurable_const)) ?_
  exact no_band ((YMGap.MeanZero.ae_cone T hT _).mono fun p hp => (norm_nonneg (spatial p)).trans hp) (half_pos hκ).le hmain

end Two

end YMGap.TwoPoint

end
end

section
open OpenAI YangMills
open MeasureTheory Set Filter Metric SchwartzMap ContDiff
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace YMGap.TwoPoint

open YMGap.WardDecay (tpt)

section Stress

open YMGap.MeanZero

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The gap of one field from the decay of its two-point function in Euclidean time. -/
theorem field_gap (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {a c : T.Tag}
    (hc : lb T c = T.theory.adjointLabel (lb T a))
    (hfix : ∀ t : ℝ, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation (tpt t)) (lb T a) = lb T a)
    {κ : ℝ} (hκ : 0 < κ) {m : ℂ} {A : ℝ} {K : ℕ}
    (hdec : ∀ x : Points 2, time (x 0) = 0 → 1 ≤ time (x 1) →
      ‖T.correlation (some T.selected) ![c, a] x - m‖ ≤ A * (1 + ‖x‖) ^ K * Real.exp (-(κ * time (x 1))))
    (f : YangMills.TestFunction) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < κ / 4} (T.theory.fields.field (lb T a) f T.theory.fields.vacuum).1 = 0 := by
  have hT := hU.wightman
  obtain ⟨G, hG⟩ := exT hU
  have hl : lb T ∘ ![c, a] = ![T.theory.adjointLabel (lb T a), lb T a] := funext fun i => by
    fin_cases i
    · exact hc
    · rfl
  have hd : ∀ R : ℝ, ∃ M : ℝ, ∀ τ : ℝ, 1 ≤ τ → ∀ X : Fin 2 → Space, ‖X‖ ≤ R →
      ‖G 2 ![T.theory.adjointLabel (lb T a), lb T a] ![0, (τ : ℂ) * Complex.I] X - m‖ ≤ M * Real.exp (-(κ / 2 * τ)) := fun R => by
    obtain ⟨E, hE0, hE⟩ := expo K (half_pos hκ)
    let N : ℝ := ‖((tx 2).symm : (Fin 2 → ℝ) × (Fin 2 → Space) →L[ℝ] Points 2)‖
    have hN : 0 ≤ N := norm_nonneg _
    refine ⟨|A| * (1 + N * (1 + |R|)) ^ K * E, fun τ hτ X hX => ?_⟩
    let p : (Fin 2 → ℝ) × (Fin 2 → Space) := (![0, τ], X)
    have hp : StrictMono p.1 := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      rw [Subsingleton.elim i 0]
      change (0 : ℝ) < τ
      linarith
    have h1 := corr_eq T hU hgr hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 ![c, a] hp
    have e1 : (fun i => (p.1 i : ℂ) * Complex.I) = ![0, (τ : ℂ) * Complex.I] := funext fun i => by
      fin_cases i <;> simp [p]
    rw [hl, e1] at h1
    have t0 : time (((tx 2).symm p) 0) = 0 := tx_t p 0
    have t1 : time (((tx 2).symm p) 1) = τ := tx_t p 1
    have h2 := hdec ((tx 2).symm p) t0 (by rw [t1]; exact hτ)
    rw [h1, t1] at h2
    refine h2.trans ?_
    have h3 : ‖(tx 2).symm p‖ ≤ N * (τ + |R|) := by
      refine (((tx 2).symm : (Fin 2 → ℝ) × (Fin 2 → Space) →L[ℝ] Points 2).le_opNorm p).trans (mul_le_mul_of_nonneg_left ?_ hN)
      refine max_le ?_ ((hX.trans (le_abs_self R)).trans (by linarith))
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      fin_cases i
      · change ‖(0 : ℝ)‖ ≤ _
        rw [norm_zero]; positivity
      · change ‖τ‖ ≤ _
        rw [Real.norm_of_nonneg (by linarith)]
        linarith [abs_nonneg R]
    have h4 : (1 + ‖(tx 2).symm p‖) ^ K ≤ (1 + N * (1 + |R|)) ^ K * (1 + τ) ^ K := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ K
      have a1 : N * (τ + |R|) ≤ N * (1 + |R|) * (1 + τ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg R]) hN
      nlinarith
    have h5 := hE τ (by linarith)
    have e2 : Real.exp (-(κ * τ)) = Real.exp (-(κ / 2 * τ)) * Real.exp (-(κ / 2 * τ)) := by rw [← Real.exp_add]; congr 1; ring
    rw [e2]
    calc _ ≤ |A| * ((1 + N * (1 + |R|)) ^ K * (1 + τ) ^ K) * (Real.exp (-(κ / 2 * τ)) * Real.exp (-(κ / 2 * τ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self A) h4 (by positivity) (abs_nonneg A)) (by positivity)
      _ = |A| * (1 + N * (1 + |R|)) ^ K * ((1 + τ) ^ K * Real.exp (-(κ / 2 * τ))) * Real.exp (-(κ / 2 * τ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) (Real.exp_nonneg _)
  obtain ⟨u, hu, hlim⟩ := YMGap.DimGap.compact_support_dense f
  let P := T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < κ / 4}
  have hcont : Continuous fun h : YangMills.TestFunction => P (T.theory.fields.field (lb T a) h T.theory.fields.vacuum).1 :=
    P.continuous.comp (hT.w1.domain.tempered (lb T a) T.theory.fields.vacuum)
  have h0 : ∀ j, P (T.theory.fields.field (lb T a) (u j) T.theory.fields.vacuum).1 = 0 := fun j => by
    have := two_gap T.theory hT hfix (hG.ok 2 _) (hG.2.2.2 2 _) (half_pos hκ) hd (hu j)
    rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at this
  have ht := (hcont.tendsto f).comp hlim
  refine tendsto_nhds_unique ht ?_
  simp only [Function.comp_def, h0]
  exact tendsto_const_nhds

/-- **The gap of the stress tensor from the decay of its two-point functions.** -/
theorem stress_gap (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v))
    {s : Axis → Axis → T.Field 4}
    (hfix : ∀ (t : ℝ) (a b : Axis), T.theory.poincare.onLabels (T.theory.poincare.pureTranslation (EuclideanSpace.single timeAxis t))
      (T.toLabel 4 (s a b)) = T.toLabel 4 (s a b))
    (hdec : ∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ c : T.Tag, T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (s a b)) ∧
      ∃ (m : ℂ) (A : ℝ) (K : ℕ), ∀ x : Points 2, time (x 0) = 0 → 1 ≤ time (x 1) →
        ‖T.correlation (some T.selected) ![c, ⟨4, s a b⟩] x - m‖ ≤ A * (1 + ‖x‖) ^ K * Real.exp (-(κ * time (x 1)))) :
    ∃ k : ℕ, ∀ (a b : Axis) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel 4 (s a b)) f T.theory.fields.vacuum).1 = 0 := by
  obtain ⟨κ, hκ, h⟩ := hdec
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < κ / 4 by positivity)
  refine ⟨k, fun a b f => ?_⟩
  obtain ⟨c, hc, m, A, K, hd⟩ := h a b
  exact YMGap.WardDecay.gap_mono _ hk.le (field_gap T hU hgr (a := ⟨4, s a b⟩) hc (fun t => hfix t a b) hκ hd f)

end Stress

end YMGap.TwoPoint

end
end

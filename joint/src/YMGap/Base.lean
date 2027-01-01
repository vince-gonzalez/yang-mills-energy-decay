import YMGap.Paths

/-! # A loop of half the length of the box

If the product along a line has half the length of a closed path, its square is at most the integral with the product along the whole closed path. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter YMGap.Glue YMGap.Paths
noncomputable section
namespace YMGap.Base

variable {X H : Type*} [MeasurableSpace X] [MeasurableSpace H] [Group H] [MeasurableMul₂ H] [MeasurableInv H]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure H} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
  {s : X → X → H → ℝ} (hs : Stp s)

/-- The integral with an observable of the whole closed path. -/
def wind (μ : Measure X) (ν : Measure H) (s : X → X → H → ℝ) (m : ℕ) (χ : H → ℝ) : ℝ := ∫ x, ∫ g, tot μ ν s m x x g * χ g ∂ν ∂μ

include hs in
/-- The whole closed path, cut in two halves. -/
lemma wind_two (R : ℕ) {χ : H → ℝ} (mχ : Measurable χ) {C : ℝ} (bχ : ∀ g, |χ g| ≤ C) :
    wind μ ν s (R + 1 + R) χ = ∫ x, ∫ z, ∫ g, ∫ h, tot μ ν s R x z g * tot μ ν s R x z h * χ (g * h⁻¹) ∂ν ∂ν ∂μ ∂μ := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have a := pw_ker (μ := μ.prod ν) (jj_ker hs) R
  have e : ∀ c, tot μ ν s (R + 1 + R) x x c * χ c = ∫ p : X × H, tot μ ν s R x p.1 p.2 * tot μ ν s R x p.1 (c⁻¹ * p.2) * χ c ∂(μ.prod ν) := fun c => by
    unfold tot; rw [pw_add (jj_ker hs), ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    have t := tot_eq (μ := μ) (ν := ν) hs R (x, c) p
    unfold tot at t
    rw [pw_symm (jj_ker hs) R p (x, c), t]
  simp_rw [e]
  have m1 : Measurable fun q : H × (X × H) => tot μ ν s R x q.2.1 q.2.2 * tot μ ν s R x q.2.1 (q.1⁻¹ * q.2.2) * χ q.1 :=
    ((tot_m hs R measurable_const (by fun_prop) (by fun_prop)).mul (tot_m hs R measurable_const (by fun_prop) (by fun_prop))).mul (mχ.comp measurable_fst)
  have b1 : ∀ c (p : X × H), |tot μ ν s R x p.1 p.2 * tot μ ν s R x p.1 (c⁻¹ * p.2) * χ c| ≤ 1 * 1 * C := fun c p => mul_abs (mul_abs (tot_abs hs _ _ _ _) (tot_abs hs _ _ _ _)) (bχ _)
  rw [swap (f := fun (c : H) (p : X × H) => tot μ ν s R x p.1 p.2 * tot μ ν s R x p.1 (c⁻¹ * p.2) * χ c) m1 b1]
  have m2 : Measurable fun p : X × H => ∫ c, tot μ ν s R x p.1 p.2 * tot μ ν s R x p.1 (c⁻¹ * p.2) * χ c ∂ν :=
    int_meas (f := fun (p : X × H) (c : H) => tot μ ν s R x p.1 p.2 * tot μ ν s R x p.1 (c⁻¹ * p.2) * χ c) (m1.comp measurable_swap)
  rw [integral_prod _ (bi m2 fun p => int_le fun c => b1 c p)]
  refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun g => ?_))
  simp only
  rw [← integral_mul_left_eq_self (fun c => tot μ ν s R x z g * tot μ ν s R x z (c⁻¹ * g) * χ c) g, ← integral_inv_eq_self (fun c => tot μ ν s R x z g * tot μ ν s R x z ((g * c)⁻¹ * g) * χ (g * c))]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only
  rw [show (g * h⁻¹)⁻¹ * g = h by group]

variable {ι : Type*} [Fintype ι] {u : ι → X → X → ℝ} {e : ι → H → ℝ} {χ : H → ℝ}

include hs in
/-- **Half the length.** -/
theorem half (R : ℕ) (mu : ∀ i, Measurable (Function.uncurry (u i))) (me : ∀ i, Measurable (e i)) (mχ : Measurable χ) {C : ℝ} (C1 : 1 ≤ C) (bu : ∀ i x z, |u i x z| ≤ C) (be : ∀ i g, |e i g| ≤ C) (bχ : ∀ g, |χ g| ≤ C)
    {D : ℝ} (hD : ∀ x z, ∑ i, u i x z ^ 2 ≤ D) (hχ : ∀ g h, ∑ i, e i g * e i h = χ (g * h⁻¹)) :
    (∫ x, ∫ z, ∫ g, tot μ ν s R x z g * (∑ i, u i x z * e i g) * pw μ (kk ν s) R z x ∂ν ∂μ ∂μ) ^ 2 ≤ wind μ ν s (R + 1 + R) χ * (D * ∫ x, pw μ (kk ν s) (R + 1 + R) x x ∂μ) := by
  have K := pw_ker (μ := μ) (kk_ker (ν := ν) hs) R
  let f : ι → X × X → ℝ := fun i p => ∫ g, tot μ ν s R p.1 p.2 g * e i g ∂ν
  let k : ι → X × X → ℝ := fun i p => u i p.1 p.2 * pw μ (kk ν s) R p.1 p.2
  have b0 : ∀ i x z g, |tot μ ν s R x z g * e i g| ≤ C := fun i x z g => by have := mul_abs (tot_abs (μ := μ) (ν := ν) hs R x z g) (be i g); rwa [one_mul] at this
  have m0 : ∀ i, Measurable fun q : (X × X) × H => tot μ ν s R q.1.1 q.1.2 q.2 * e i q.2 := fun i => (tot_m hs R (by fun_prop) (by fun_prop) (by fun_prop)).mul ((me i).comp measurable_snd)
  have bf : ∀ i p, |f i p| ≤ C := fun i p => int_le fun g => b0 i _ _ g
  have mf : ∀ i, Measurable (f i) := fun i => int_meas (f := fun (p : X × X) g => tot μ ν s R p.1 p.2 g * e i g) (m0 i)
  have bk : ∀ i p, |k i p| ≤ C := fun i p => by have := mul_abs (bu i p.1 p.2) (K.abs p.1 p.2); rwa [mul_one] at this
  have mk : ∀ i, Measurable (k i) := fun i => (mu i).mul (K.m measurable_fst measurable_snd)
  have cs := schwarz (ν := μ.prod μ) mf mk bf bk
  have e1 : ∑ i, ∫ p, f i p * k i p ∂(μ.prod μ) = ∫ x, ∫ z, ∫ g, tot μ ν s R x z g * (∑ i, u i x z * e i g) * pw μ (kk ν s) R z x ∂ν ∂μ ∂μ := by
    have i1 : ∀ i, Integrable (fun p => f i p * k i p) (μ.prod μ) := fun i => bi ((mf i).mul (mk i)) fun p => mul_abs (bf i p) (bk i p)
    rw [← integral_finsetSum _ fun i _ => i1 i]
    have i2 : Integrable (fun p => ∑ i, f i p * k i p) (μ.prod μ) := integrable_finsetSum _ fun i _ => i1 i
    rw [integral_prod _ i2]
    refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun z => ?_))
    simp only [f, k]
    have r : ∀ g, tot μ ν s R x z g * (∑ i, u i x z * e i g) * pw μ (kk ν s) R z x = ∑ i, (tot μ ν s R x z g * e i g) * (u i x z * pw μ (kk ν s) R x z) := fun g => by
      rw [K.symm z x, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [r]
    have i3 : ∀ i, Integrable (fun g => tot μ ν s R x z g * e i g) ν := fun i => bi ((tot_m hs R measurable_const measurable_const measurable_id).mul (me i)) fun g => b0 i x z g
    rw [integral_finsetSum _ fun i _ => (i3 i).mul_const _]
    simp_rw [integral_mul_const]
  have e2 : ∑ i, ∫ p, f i p ^ 2 ∂(μ.prod μ) = wind μ ν s (R + 1 + R) χ := by
    rw [wind_two hs R mχ bχ]
    have i1 : ∀ i, Integrable (fun p => f i p ^ 2) (μ.prod μ) := fun i => bi ((mf i).pow_const 2) (C := C * C) fun p => by rw [sq]; exact mul_abs (bf i p) (bf i p)
    rw [← integral_finsetSum _ fun i _ => i1 i]
    have i2 : Integrable (fun p => ∑ i, f i p ^ 2) (μ.prod μ) := integrable_finsetSum _ fun i _ => i1 i
    rw [integral_prod _ i2]
    refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun z => ?_))
    simp only [f]
    have i3 : ∀ i, Integrable (fun g => tot μ ν s R x z g * e i g) ν := fun i => bi ((tot_m hs R measurable_const measurable_const measurable_id).mul (me i)) fun g => b0 i x z g
    have r : ∀ g h, tot μ ν s R x z g * tot μ ν s R x z h * χ (g * h⁻¹) = ∑ i, (tot μ ν s R x z g * e i g) * (tot μ ν s R x z h * e i h) := fun g h => by
      rw [← hχ, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [r]
    have r2 : ∀ g, ∫ h, ∑ i, (tot μ ν s R x z g * e i g) * (tot μ ν s R x z h * e i h) ∂ν = ∑ i, (tot μ ν s R x z g * e i g) * ∫ h, tot μ ν s R x z h * e i h ∂ν := fun g => by
      rw [integral_finsetSum _ fun i _ => (i3 i).const_mul _]; simp_rw [integral_const_mul]
    simp_rw [r2]
    rw [integral_finsetSum _ fun i _ => (i3 i).mul_const _]
    simp_rw [integral_mul_const, sq]
  have e3 : ∑ i, ∫ p, k i p ^ 2 ∂(μ.prod μ) ≤ D * ∫ x, pw μ (kk ν s) (R + 1 + R) x x ∂μ := by
    have i1 : ∀ i, Integrable (fun p => k i p ^ 2) (μ.prod μ) := fun i => bi ((mk i).pow_const 2) (C := C * C) fun p => by rw [sq]; exact mul_abs (bk i p) (bk i p)
    have iH : Integrable (fun p : X × X => pw μ (kk ν s) R p.1 p.2 * pw μ (kk ν s) R p.2 p.1) (μ.prod μ) := bi ((K.m measurable_fst measurable_snd).mul (K.m measurable_snd measurable_fst)) fun p => mul_abs (K.abs p.1 p.2) (K.abs p.2 p.1)
    rw [← integral_finsetSum _ fun i _ => i1 i]
    have r : ∫ x, pw μ (kk ν s) (R + 1 + R) x x ∂μ = ∫ p : X × X, pw μ (kk ν s) R p.1 p.2 * pw μ (kk ν s) R p.2 p.1 ∂(μ.prod μ) := by
      rw [integral_prod _ iH]; simp_rw [pw_add (kk_ker hs)]
    rw [r, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun i _ => i1 i) (iH.const_mul D) fun p => ?_
    simp only [k, mul_pow]
    rw [← Finset.sum_mul, K.symm p.2 p.1, ← sq]
    exact mul_le_mul_of_nonneg_right (hD _ _) (sq_nonneg _)
  rw [e1, e2] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left e3 ?_)
  rw [← e2]; exact Finset.sum_nonneg fun i _ => integral_nonneg fun p => sq_nonneg _

end YMGap.Base
end
#print axioms YMGap.Base.half

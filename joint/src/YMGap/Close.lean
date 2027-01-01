import YMGap.Base

/-! # Closed paths with an observable -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter YMGap.Glue YMGap.Paths YMGap.Base
noncomputable section
namespace YMGap.Close

variable {X H : Type*} [MeasurableSpace X] [MeasurableSpace H] [Group H] [MeasurableMul₂ H] [MeasurableInv H]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure H} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
  {s : X → X → H → ℝ} (hs : Stp s) (o : X × H)

/-- The weight of a closed path times an observable of the first `R` steps. -/
def clo (s : X → X → H → ℝ) (o : X × H) (m R : ℕ) (Φ : X → X → H → ℝ) (q : Fin (m + 1) → X × H) : ℝ := wt s m q (q 0).1 * Φ (q 0).1 (at' o q R).1 (hol o R q)

include hs in
lemma clo_m (m R : ℕ) {Φ : X → X → H → ℝ} (mΦ : Measurable fun p : (X × X) × H => Φ p.1.1 p.1.2 p.2) : Measurable (clo s o m R Φ) := by
  have m0 : Measurable fun q : Fin (m + 1) → X × H => (q 0).1 := measurable_fst.comp (measurable_pi_apply 0)
  have a : Measurable fun q : Fin (m + 1) → X × H => wt s m q (q 0).1 := (wt_m hs m).comp (measurable_id.prodMk m0)
  have b : Measurable fun q : Fin (m + 1) → X × H => Φ (q 0).1 (at' o q R).1 (hol o R q) := mΦ.comp ((m0.prodMk (measurable_fst.comp (at_m o _ R))).prodMk (hol_m o R _))
  exact a.mul b

include hs in
lemma clo_part (n R : ℕ) {Φ : X → X → H → ℝ} (mΦ : Measurable fun p : (X × X) × H => Φ p.1.1 p.1.2 p.2) {C : ℝ} (bΦ : ∀ x z g, |Φ x z g| ≤ C) :
    ∫ q, clo s o (n + 1 + R) (R + 1) Φ q ∂(Measure.pi fun _ : Fin (n + 1 + R + 1) => μ.prod ν) = ∫ x, ∫ z, ∫ g, tot μ ν s R x z g * Φ x z g * pw μ (kk ν s) n z x ∂ν ∂μ ∂μ := by
  rw [pint_all _ (clo_m hs o _ _ mΦ) fun q => mul_abs (wt_abs hs _ _ _) (bΦ _ _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have mΨ : Measurable (Function.uncurry fun (g : H) (z : X) => Φ x z g) := mΦ.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  exact part hs o n R x x mΨ fun g z => bΦ _ _ _

include hs in
lemma clo_whole (m : ℕ) {χ : H → ℝ} (mχ : Measurable χ) {C : ℝ} (bχ : ∀ g, |χ g| ≤ C) :
    ∫ q, clo s o m (m + 1) (fun _ _ g => χ g) q ∂(Measure.pi fun _ : Fin (m + 1) => μ.prod ν) = wind μ ν s m χ := by
  rw [pint_all _ (clo_m hs o _ _ (mχ.comp measurable_snd)) fun q => mul_abs (wt_abs hs _ _ _) (bχ _)]
  exact integral_congr_ae (Eventually.of_forall fun x => whole hs o m x x mχ bχ)

variable {ι : Type*} [Fintype ι] {m : ι → X × H → ℝ}

include hs in
/-- The observable as a sum of products of functions at the two ends. -/
lemma clo_glued (n R : ℕ) {Φ : X → X → H → ℝ} (mm : ∀ c, Measurable (m c)) {C : ℝ} (bm : ∀ c p, |m c p| ≤ C) (h : ∀ x z a g, ∑ c, m c (x, a) * m c (z, a * g) = Φ x z g) :
    ∫ x, ∫ z, ∫ g, tot μ ν s R x z g * Φ x z g * pw μ (kk ν s) n z x ∂ν ∂μ ∂μ = glued (μ.prod ν) (jj s) (up (kk ν s)) m R n := by
  have hK := kk_ker (ν := ν) hs
  have K := pw_ker (μ := μ) hK n
  unfold glued
  simp_rw [up_pw hK, tot_eq hs]
  let f : ι → X × H → X × H → ℝ := fun c p q => m c p * m c q * tot μ ν s R p.1 q.1 (p.2⁻¹ * q.2) * pw μ (kk ν s) n p.1 q.1
  have mf : ∀ c, Measurable (Function.uncurry (f c)) := fun c =>
    ((((mm c).comp measurable_fst).mul ((mm c).comp measurable_snd)).mul (tot_m hs R (by fun_prop) (by fun_prop) (by fun_prop))).mul (K.m (by fun_prop) (by fun_prop))
  have bf : ∀ c p q, |f c p q| ≤ C * C * 1 * 1 := fun c p q => mul_abs (mul_abs (mul_abs (bm c p) (bm c q)) (tot_abs hs _ _ _ _)) (K.abs _ _)
  have sumf : ∀ p q, ∑ c, f c p q = tot μ ν s R p.1 q.1 (p.2⁻¹ * q.2) * Φ p.1 q.1 (p.2⁻¹ * q.2) * pw μ (kk ν s) n q.1 p.1 := fun p q => by
    have := h p.1 q.1 p.2 (p.2⁻¹ * q.2)
    rw [mul_inv_cancel_left] at this
    rw [← this, K.symm q.1 p.1, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by simp only [f]; ring
  have i1 : ∀ c p, Integrable (f c p) (μ.prod ν) := fun c p => bi ((mf c).comp measurable_prodMk_left) (bf c p)
  have i2 : ∀ c, Integrable (fun p => ∫ q, f c p q ∂(μ.prod ν)) (μ.prod ν) := fun c => bi (int_meas (mf c)) fun p => int_le (bf c p)
  show _ = ∑ c, ∫ p, ∫ q, f c p q ∂(μ.prod ν) ∂(μ.prod ν)
  rw [← integral_finsetSum _ fun c _ => i2 c]
  have e1 : ∀ p, ∑ c, ∫ q, f c p q ∂(μ.prod ν) = ∫ z, ∫ g, tot μ ν s R p.1 z g * Φ p.1 z g * pw μ (kk ν s) n z p.1 ∂ν ∂μ := fun p => by
    rw [← integral_finsetSum _ fun c _ => i1 c p]
    have i3 : Integrable (fun q => ∑ c, f c p q) (μ.prod ν) := integrable_finsetSum _ fun c _ => i1 c p
    rw [integral_prod _ i3]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    simp_rw [sumf]
    exact integral_mul_left_eq_self (fun g => tot μ ν s R p.1 z g * Φ p.1 z g * pw μ (kk ν s) n z p.1) p.2⁻¹
  have i4 : Integrable (fun p => ∑ c, ∫ q, f c p q ∂(μ.prod ν)) (μ.prod ν) := integrable_finsetSum _ fun c _ => i2 c
  rw [integral_prod _ i4]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [e1]
  rw [integral_const, probReal_univ, one_smul]

/-- The sum over the states. -/
def st (μ : Measure X) (ν : Measure H) (s : X → X → H → ℝ) (m : ℕ) : ℝ := ∫ x, pw μ (kk ν s) m x x ∂μ

include hs in
lemma st_up (m : ℕ) : ∫ p, pw (μ.prod ν) (up (H := H) (kk ν s)) m p p ∂(μ.prod ν) = st μ ν s m := by
  have hK := kk_ker (ν := ν) hs
  have K := pw_ker (μ := μ) hK m
  simp_rw [up_pw hK]
  have i : Integrable (fun p : X × H => pw μ (kk ν s) m p.1 p.1) (μ.prod ν) := bi (K.m measurable_fst measurable_fst) fun p => K.abs _ _
  rw [integral_prod _ i]; simp [st]

include hs in
/-- The kernel is the integral over the group element. -/
lemma tot_int (R : ℕ) (x z : X) : ∫ g, tot μ ν s R x z g ∂ν = pw μ (kk ν s) R x z := by
  have h1 := whole (μ := μ) (ν := ν) hs (x, 1) R x z (Ψ := fun _ => 1) (C := 1) measurable_const fun _ => by simp
  have h2 := plain (μ := μ) (ν := ν) hs R x z
  simp only [mul_one] at h1
  rw [← h1, h2]

/-- The closed path integral for the observable of two slices. -/
def duo (μ : Measure X) (k : X → X → ℝ) (Φ : X → X → ℝ) (R n : ℕ) : ℝ := ∫ x, ∫ z, Φ x z * pw μ k R x z * pw μ k n x z ∂μ ∂μ

include hs in
lemma clo_duo (n R : ℕ) {Φ : X → X → ℝ} (mΦ : Measurable (Function.uncurry Φ)) {C : ℝ} (bΦ : ∀ x z, |Φ x z| ≤ C) :
    ∫ q, clo s o (n + 1 + R) (R + 1) (fun x z _ => Φ x z) q ∂(Measure.pi fun _ : Fin (n + 1 + R + 1) => μ.prod ν) = duo μ (kk ν s) Φ R n := by
  rw [clo_part hs o n R (Φ := fun x z _ => Φ x z) (mΦ.comp measurable_fst) fun x z _ => bΦ x z]
  refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp only
  simp_rw [mul_assoc]
  rw [integral_mul_const, tot_int hs, pw_symm (kk_ker hs) n z x]; ring

lemma duo_glued {k : X → X → ℝ} (hk : Ker k) (R n : ℕ) {Φ : X → X → ℝ} {f : ι → X → ℝ} (mf : ∀ c, Measurable (f c)) {C : ℝ} (bf : ∀ c x, |f c x| ≤ C) (h : ∀ x z, ∑ c, f c x * f c z = Φ x z) :
    duo μ k Φ R n = glued μ k k f R n := by
  have K1 := pw_ker (μ := μ) hk R
  have K2 := pw_ker (μ := μ) hk n
  let F : ι → X → X → ℝ := fun c x z => f c x * f c z * pw μ k R x z * pw μ k n x z
  have mF : ∀ c, Measurable (Function.uncurry (F c)) := fun c => ((((mf c).comp measurable_fst).mul ((mf c).comp measurable_snd)).mul K1.meas).mul K2.meas
  have bF : ∀ c x z, |F c x z| ≤ C * C * 1 * 1 := fun c x z => mul_abs (mul_abs (mul_abs (bf c x) (bf c z)) (K1.abs _ _)) (K2.abs _ _)
  show _ = ∑ c, ∫ x, ∫ z, F c x z ∂μ ∂μ
  rw [← integral_finsetSum _ fun c _ => bi (int_meas (mF c)) fun x => int_le (bF c x)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have i : ∀ c, Integrable (fun z => F c x z) μ := fun c => bi ((mF c).comp measurable_prodMk_left) (bF c x)
  rw [← integral_finsetSum _ fun c _ => i c]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [F]
  rw [← h, Finset.sum_mul, Finset.sum_mul]

end YMGap.Close
end
#print axioms YMGap.Close.clo_glued
#print axioms YMGap.Close.duo_glued
#print axioms YMGap.Close.clo_duo

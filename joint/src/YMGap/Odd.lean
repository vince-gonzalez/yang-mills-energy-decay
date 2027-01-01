import YMGap.Close

/-! # Two odd functions and the cost of a symmetry

`c` is a symmetry of the kernel with `c (c x) = x`. An observable which changes its sign under `c` in one slice only sees the odd part of the kernel. Its integral is bounded by the cost of closing the path with `c`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter YMGap.Glue YMGap.Close
noncomputable section
namespace YMGap.Odd

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} (hk : Ker k) {c : X → X} (hc : MeasurePreserving c μ μ)
  (sym : ∀ x y, k (c x) (c y) = k x y)

include hc in
lemma sub_int {f : X → ℝ} (hf : Measurable f) : ∫ x, f (c x) ∂μ = ∫ x, f x ∂μ := by
  have h := integral_map (μ := μ) hc.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [hc.map_eq] at h; exact h.symm

include hk hc sym in
lemma pw_sym (n : ℕ) : ∀ x y, pw μ k n (c x) (c y) = pw μ k n x y := by
  induction n with
  | zero => exact sym
  | succ n ih =>
    intro x y
    have a := pw_ker (μ := μ) hk n
    have m : Measurable fun z => k (c x) z * pw μ k n z (c y) := (hk.m measurable_const measurable_id).mul (a.m measurable_id measurable_const)
    show ∫ z, k (c x) z * pw μ k n z (c y) ∂μ = ∫ z, k x z * pw μ k n z y ∂μ
    rw [← sub_int hc m]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; rw [sym, ih])

/-- The cost of the symmetry. -/
def cost (μ : Measure X) (k : X → X → ℝ) (n : ℕ) (c : X → X) : ℝ := ∫ x, pw μ k n x x ∂μ - ∫ x, pw μ k n x (c x) ∂μ

include hk hc sym in
/-- **The bound by the cost.** -/
theorem odd_bound (R : ℕ) {Φ : X → X → ℝ} (mΦ : Measurable (Function.uncurry Φ)) {B : ℝ} (bΦ : ∀ x z, |Φ x z| ≤ B) (odd : ∀ x z, Φ (c x) z = -Φ x z) :
    duo μ k Φ R R ^ 2 ≤ 2 * B ^ 2 * cost μ k (R + 1 + R) c * ∫ x, pw μ k (R + 1 + R) x x ∂μ := by
  have K := pw_ker (μ := μ) hk R
  have P := pw_ker (μ := μ) hk (R + 1 + R)
  have mc := hc.measurable
  let E : X → X → ℝ := fun x z => (pw μ k R x z - pw μ k R (c x) z) / 2
  let g : X → X → ℝ := fun x z => pw μ k R x z + pw μ k R (c x) z
  have mKc : Measurable fun p : X × X => pw μ k R (c p.1) p.2 := K.m (mc.comp measurable_fst) measurable_snd
  have mE : Measurable (Function.uncurry E) := (K.meas.sub mKc).div_const 2
  have mg : Measurable (Function.uncurry g) := K.meas.add mKc
  have bE : ∀ x z, |E x z| ≤ 1 := fun x z => by
    have a := abs_le.1 (K.abs x z); have b := abs_le.1 (K.abs (c x) z)
    exact abs_le.2 ⟨by simp only [E]; linarith [a.1, b.2], by simp only [E]; linarith [a.2, b.1]⟩
  have bg : ∀ x z, |g x z| ≤ 2 := fun x z => by
    have a := abs_le.1 (K.abs x z); have b := abs_le.1 (K.abs (c x) z)
    exact abs_le.2 ⟨by simp only [g]; linarith [a.1, b.1], by simp only [g]; linarith [a.2, b.2]⟩
  have B0 : 0 ≤ B := by
    obtain ⟨x⟩ : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := μ); rw [Measure.eq_zero_of_isEmpty μ] at this; simp at this
    exact (abs_nonneg _).trans (bΦ x x)
  -- the integral of the square
  have diag : ∀ x, ∫ z, pw μ k R x z ^ 2 ∂μ = pw μ k (R + 1 + R) x x := fun x => by
    rw [pw_add hk]; exact integral_congr_ae (Eventually.of_forall fun z => by simp only; rw [K.symm z x, sq])
  have i0 : ∀ u v : X, Integrable (fun z => pw μ k R u z * pw μ k R v z) μ := fun u v => bi ((K.m measurable_const measurable_id).mul (K.m measurable_const measurable_id)) fun z => mul_abs (K.abs _ _) (K.abs _ _)
  have iP : Integrable (fun x => pw μ k (R + 1 + R) x x) μ := bi (P.m measurable_id measurable_id) fun x => P.abs _ _
  have iPc : Integrable (fun x => pw μ k (R + 1 + R) x (c x)) μ := bi (P.m measurable_id mc) fun x => P.abs _ _
  have cr : ∀ u v, ∫ z, pw μ k R u z * pw μ k R v z ∂μ = pw μ k (R + 1 + R) u v := fun u v => by
    rw [pw_add hk]; exact integral_congr_ae (Eventually.of_forall fun z => by simp only; rw [K.symm z v])
  have e1 : ∫ x, ∫ z, E x z ^ 2 ∂μ ∂μ = cost μ k (R + 1 + R) c / 2 := by
    have a : ∀ x, ∫ z, E x z ^ 2 ∂μ = (1 / 2) * (pw μ k (R + 1 + R) x x - pw μ k (R + 1 + R) x (c x)) := fun x => by
      have r : ∀ z, E x z ^ 2 = (1 / 4) * (pw μ k R x z * pw μ k R x z + pw μ k R (c x) z * pw μ k R (c x) z) - (1 / 2) * (pw μ k R x z * pw μ k R (c x) z) := fun z => by simp only [E]; ring
      simp_rw [r]
      have j1 : Integrable (fun z => pw μ k R x z * pw μ k R x z + pw μ k R (c x) z * pw μ k R (c x) z) μ := (i0 x x).add (i0 (c x) (c x))
      rw [integral_sub (j1.const_mul _) ((i0 x (c x)).const_mul _), integral_const_mul, integral_const_mul, integral_add (i0 _ _) (i0 _ _), cr, cr, cr, pw_sym hk hc sym]
      ring
    simp_rw [a]
    rw [integral_const_mul, integral_sub iP iPc]; unfold cost; ring
  have e2 : ∫ x, ∫ z, g x z ^ 2 ∂μ ∂μ ≤ 4 * ∫ x, pw μ k (R + 1 + R) x x ∂μ := by
    rw [← integral_const_mul]
    have m2 : Measurable (Function.uncurry fun x z => g x z ^ 2) := mg.pow_const 2
    have b2 : ∀ x z, |g x z ^ 2| ≤ 2 * 2 := fun x z => by rw [sq]; exact mul_abs (bg x z) (bg x z)
    refine integral_mono (bi (int_meas m2) fun x => int_le (b2 x)) (iP.const_mul 4) fun x => ?_
    have j1 : Integrable (fun z => pw μ k R x z * pw μ k R x z + pw μ k R (c x) z * pw μ k R (c x) z) μ := (i0 x x).add (i0 (c x) (c x))
    have le : ∫ z, g x z ^ 2 ∂μ ≤ ∫ z, 2 * (pw μ k R x z * pw μ k R x z + pw μ k R (c x) z * pw μ k R (c x) z) ∂μ := by
      refine integral_mono (bi (m2.comp measurable_prodMk_left) (b2 x)) (j1.const_mul 2) fun z => ?_
      simp only [g]; nlinarith [sq_nonneg (pw μ k R x z - pw μ k R (c x) z)]
    refine le.trans_eq ?_
    rw [integral_const_mul, integral_add (i0 _ _) (i0 _ _), cr, cr, pw_sym hk hc sym]; ring
  -- the odd part
  let F : X → X → ℝ := fun x z => Φ x z * pw μ k R x z * pw μ k R x z
  have mF : Measurable (Function.uncurry F) := (mΦ.mul K.meas).mul K.meas
  have bF : ∀ x z, |F x z| ≤ B * 1 * 1 := fun x z => mul_abs (mul_abs (bΦ x z) (K.abs _ _)) (K.abs _ _)
  have mFi : Measurable fun x => ∫ z, F x z ∂μ := int_meas mF
  have fl : ∫ x, ∫ z, F (c x) z ∂μ ∂μ = duo μ k Φ R R := sub_int hc mFi
  have e3 : duo μ k Φ R R = ∫ p : X × X, (Φ p.1 p.2 * E p.1 p.2) * g p.1 p.2 ∂(μ.prod μ) := by
    have mT : Measurable fun p : X × X => (Φ p.1 p.2 * E p.1 p.2) * g p.1 p.2 := (mΦ.mul mE).mul mg
    rw [integral_prod _ (bi mT fun p => mul_abs (mul_abs (bΦ _ _) (bE _ _)) (bg _ _))]
    have r : ∀ x, ∫ z, (Φ x z * E x z) * g x z ∂μ = (1 / 2) * (∫ z, F x z ∂μ + ∫ z, F (c x) z ∂μ) := fun x => by
      have j : ∀ u, Integrable (fun z => F u z) μ := fun u => bi (mF.comp measurable_prodMk_left) (bF u)
      rw [← integral_add (j x) (j (c x)), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [F, E, g, odd]; ring
    simp_rw [r]
    have j1 : Integrable (fun x => ∫ z, F x z ∂μ) μ := bi mFi fun x => int_le (bF x)
    have j2 : Integrable (fun x => ∫ z, F (c x) z ∂μ) μ := bi (mFi.comp mc) fun x => int_le (bF (c x))
    rw [integral_const_mul, integral_add j1 j2, fl]
    show duo μ k Φ R R = 1 / 2 * (duo μ k Φ R R + duo μ k Φ R R); ring
  have cs := schwarz (ν := μ.prod μ) (ι := Unit) (f := fun _ p => Φ p.1 p.2 * E p.1 p.2) (g := fun _ p => g p.1 p.2) (C := B + 2) (fun _ => mΦ.mul mE) (fun _ => mg)
    (fun _ p => by have := mul_abs (bΦ p.1 p.2) (bE p.1 p.2); linarith) fun _ p => by have := bg p.1 p.2; linarith
  simp only [Finset.univ_unique, Finset.sum_singleton] at cs
  rw [← e3] at cs
  have m1 : Measurable fun p : X × X => (Φ p.1 p.2 * E p.1 p.2) ^ 2 := (mΦ.mul mE).pow_const 2
  have mE2 : Measurable fun p : X × X => E p.1 p.2 ^ 2 := mE.pow_const 2
  have bE2 : ∀ p : X × X, |E p.1 p.2 ^ 2| ≤ 1 * 1 := fun p => by rw [sq]; exact mul_abs (bE _ _) (bE _ _)
  have iE2 : Integrable (fun p : X × X => E p.1 p.2 ^ 2) (μ.prod μ) := bi mE2 bE2
  have f1 : ∫ p : X × X, (Φ p.1 p.2 * E p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ B ^ 2 * (cost μ k (R + 1 + R) c / 2) := by
    rw [← e1, ← integral_prod (fun p : X × X => E p.1 p.2 ^ 2) iE2, ← integral_const_mul]
    refine integral_mono (bi m1 (C := (B * 1) * (B * 1)) fun p => by rw [sq]; exact mul_abs (mul_abs (bΦ _ _) (bE _ _)) (mul_abs (bΦ _ _) (bE _ _))) (iE2.const_mul _) fun p => ?_
    simp only [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (bΦ _ _)).1 (abs_le.1 (bΦ _ _)).2) (sq_nonneg _)
  have ig : Integrable (fun p : X × X => g p.1 p.2 ^ 2) (μ.prod μ) := bi (mg.pow_const 2) (C := 2 * 2) fun p => by rw [sq]; exact mul_abs (bg _ _) (bg _ _)
  have f2 : ∫ p : X × X, g p.1 p.2 ^ 2 ∂(μ.prod μ) ≤ 4 * ∫ x, pw μ k (R + 1 + R) x x ∂μ := by rw [integral_prod _ ig]; exact e2
  have n2 : 0 ≤ ∫ p : X × X, g p.1 p.2 ^ 2 ∂(μ.prod μ) := integral_nonneg fun p => sq_nonneg _
  have n1 : 0 ≤ B ^ 2 * (cost μ k (R + 1 + R) c / 2) := (integral_nonneg fun p => sq_nonneg _).trans f1
  refine cs.trans ((mul_le_mul f1 f2 n2 n1).trans_eq (by ring))

end YMGap.Odd
end
#print axioms YMGap.Odd.odd_bound

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-! # Two kernels glued along their ends

`j` and `k` are bounded symmetric kernels on a probability space. Functions `m c` sit where a path of `j` meets a path of `k`. Twice the length on both sides bounds the square of the glued integral. -/

set_option autoImplicit false
open MeasureTheory Filter
noncomputable section
namespace YMGap.Glue

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

lemma bi {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν] {f : Z → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)

lemma int_le {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] {f : Z → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂ν| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := C) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  simpa using this

lemma int_meas {Z : Type*} [MeasurableSpace Z] {f : Z → Y → ℝ} (hf : Measurable (Function.uncurry f)) : Measurable fun z => ∫ y, f z y ∂μ :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma swap {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] {f : Y → Z → ℝ} (hf : Measurable (Function.uncurry f)) {C : ℝ} (h : ∀ x y, |f x y| ≤ C) :
    ∫ x, ∫ y, f x y ∂ν ∂μ = ∫ y, ∫ x, f x y ∂μ ∂ν := integral_integral_swap (bi hf fun p => h p.1 p.2)

/-- A kernel between 0 and 1, symmetric. -/
structure Ker (j : Y → Y → ℝ) : Prop where
  meas : Measurable (Function.uncurry j)
  nonneg : ∀ x y, 0 ≤ j x y
  le : ∀ x y, j x y ≤ 1
  symm : ∀ x y, j x y = j y x

/-- The kernel of `n + 1` steps. -/
def pw (μ : Measure Y) (j : Y → Y → ℝ) : ℕ → Y → Y → ℝ
  | 0 => j
  | n + 1 => fun x y => ∫ z, j x z * pw μ j n z y ∂μ

lemma Ker.abs {j : Y → Y → ℝ} (h : Ker j) (x y : Y) : |j x y| ≤ 1 := abs_le.2 ⟨by linarith [h.nonneg x y], h.le x y⟩

lemma Ker.m {j : Y → Y → ℝ} (h : Ker j) {Z : Type*} [MeasurableSpace Z] {f g : Z → Y} (hf : Measurable f) (hg : Measurable g) : Measurable fun z => j (f z) (g z) := h.meas.comp (hf.prodMk hg)

lemma mul_abs {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Two steps of two kernels. -/
lemma comp_basic {a b : Y → Y → ℝ} (ma : Measurable (Function.uncurry a)) (mb : Measurable (Function.uncurry b)) (a0 : ∀ x y, 0 ≤ a x y) (a1 : ∀ x y, a x y ≤ 1) (b0 : ∀ x y, 0 ≤ b x y) (b1 : ∀ x y, b x y ≤ 1) :
    Measurable (Function.uncurry fun x y => ∫ z, a x z * b z y ∂μ) ∧ (∀ x y, 0 ≤ ∫ z, a x z * b z y ∂μ) ∧ ∀ x y, ∫ z, a x z * b z y ∂μ ≤ 1 := by
  refine ⟨?_, fun x y => integral_nonneg fun z => mul_nonneg (a0 _ _) (b0 _ _), fun x y => (le_abs_self _).trans (int_le fun z => ?_)⟩
  · exact int_meas (f := fun (p : Y × Y) z => a p.1 z * b z p.2) ((ma.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (mb.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  · rw [abs_of_nonneg (mul_nonneg (a0 _ _) (b0 _ _))]; exact mul_le_one₀ (a1 _ _) (b0 _ _) (b1 _ _)

section
variable {j : Y → Y → ℝ} (h : Ker j)

include h in
lemma pw_basic (n : ℕ) : Measurable (Function.uncurry (pw μ j n)) ∧ (∀ x y, 0 ≤ pw μ j n x y) ∧ ∀ x y, pw μ j n x y ≤ 1 := by
  induction n with
  | zero => exact ⟨h.meas, h.nonneg, h.le⟩
  | succ n ih => exact comp_basic h.meas ih.1 h.nonneg h.le ih.2.1 ih.2.2

include h in
lemma pw_add (m n : ℕ) : ∀ x y, pw μ j (m + 1 + n) x y = ∫ z, pw μ j m x z * pw μ j n z y ∂μ := by
  induction m with
  | zero => intro x y; rw [show 0 + 1 + n = n + 1 by omega]; rfl
  | succ m ih =>
    intro x y
    have a := pw_basic (μ := μ) h m; have b := pw_basic (μ := μ) h n
    rw [show m + 1 + 1 + n = (m + 1 + n) + 1 by omega]
    show ∫ u, j x u * pw μ j (m + 1 + n) u y ∂μ = ∫ z, (∫ u, j x u * pw μ j m u z ∂μ) * pw μ j n z y ∂μ
    simp_rw [ih, ← integral_const_mul, ← integral_mul_const]
    rw [swap (C := 1)]
    · simp_rw [mul_assoc]
    · exact (h.m measurable_const measurable_fst).mul ((a.1.comp measurable_id).mul (b.1.comp (measurable_snd.prodMk measurable_const)))
    · intro u z
      rw [abs_of_nonneg (mul_nonneg (h.nonneg _ _) (mul_nonneg (a.2.1 _ _) (b.2.1 _ _)))]
      exact mul_le_one₀ (h.le _ _) (mul_nonneg (a.2.1 _ _) (b.2.1 _ _)) (mul_le_one₀ (a.2.2 _ _) (b.2.1 _ _) (b.2.2 _ _))

include h in
lemma pw_symm (n : ℕ) : ∀ x y, pw μ j n x y = pw μ j n y x := by
  induction n with
  | zero => exact h.symm
  | succ n ih =>
    intro x y
    have e := pw_add (μ := μ) h n 0 y x
    rw [show n + 1 + 0 = n + 1 by omega] at e
    rw [e]
    show ∫ z, j x z * pw μ j n z y ∂μ = ∫ z, pw μ j n y z * j z x ∂μ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; rw [h.symm x z, ih z y, mul_comm]

include h in
lemma pw_ker (n : ℕ) : Ker (pw μ j n) := ⟨(pw_basic h n).1, (pw_basic h n).2.1, (pw_basic h n).2.2, pw_symm h n⟩
end

attribute [local irreducible] pw

/-- A quadratic which is never negative. -/
lemma quad {A B D : ℝ} (q : ∀ t : ℝ, 0 ≤ D * (t * t) + 2 * B * t + A) : B ^ 2 ≤ A * D := by
  have := discrim_le_zero q
  unfold discrim at this
  linarith [this, show (2 * B) ^ 2 - 4 * D * A = 4 * (B ^ 2 - A * D) by ring]

lemma expand {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] {f g : Z → ℝ} (i1 : Integrable (fun x => f x ^ 2) ν) (i2 : Integrable (fun x => f x * g x) ν) (i3 : Integrable (fun x => g x ^ 2) ν) (t : ℝ) :
    ∫ x, (f x + t * g x) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν + 2 * t * ∫ x, f x * g x ∂ν + t * t * ∫ x, g x ^ 2 ∂ν := by
  have e : ∀ x, (f x + t * g x) ^ 2 = f x ^ 2 + 2 * t * (f x * g x) + t * t * g x ^ 2 := fun x => by ring
  simp_rw [e]
  have i12 : Integrable (fun x => f x ^ 2 + 2 * t * (f x * g x)) ν := i1.add (i2.const_mul (2 * t))
  rw [integral_add i12 (i3.const_mul (t * t)), integral_add i1 (i2.const_mul (2 * t)), integral_const_mul, integral_const_mul]

/-- The square of a sum of integrals of products. -/
lemma schwarz {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι] {f g : ι → Z → ℝ} (hf : ∀ c, Measurable (f c)) (hg : ∀ c, Measurable (g c)) {C : ℝ}
    (bf : ∀ c x, |f c x| ≤ C) (bg : ∀ c x, |g c x| ≤ C) : (∑ c, ∫ x, f c x * g c x ∂ν) ^ 2 ≤ (∑ c, ∫ x, f c x ^ 2 ∂ν) * ∑ c, ∫ x, g c x ^ 2 ∂ν := by
  have sq' : ∀ {u : Z → ℝ}, (∀ x, |u x| ≤ C) → ∀ x, |u x ^ 2| ≤ C * C := fun hu x => by rw [sq]; exact mul_abs (hu x) (hu x)
  refine quad fun t => ?_
  have e : (∑ c, ∫ x, g c x ^ 2 ∂ν) * (t * t) + 2 * (∑ c, ∫ x, f c x * g c x ∂ν) * t + ∑ c, ∫ x, f c x ^ 2 ∂ν = ∑ c, ∫ x, (f c x + t * g c x) ^ 2 ∂ν := by
    simp_rw [fun c => expand (bi (ν := ν) ((hf c).pow_const 2) (sq' (bf c))) (bi ((hf c).mul (hg c)) fun x => mul_abs (bf c x) (bg c x)) (bi ((hg c).pow_const 2) (sq' (bg c))) t, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [e]; exact Finset.sum_nonneg fun c _ => integral_nonneg fun x => sq_nonneg _

/-- The glued integral: `r + 1` steps of `j`, then `s + 1` steps of `k`. -/
def glued (μ : Measure Y) {ι : Type*} [Fintype ι] (j k : Y → Y → ℝ) (m : ι → Y → ℝ) (r s : ℕ) : ℝ :=
  ∑ c, ∫ x, ∫ y, m c x * m c y * pw μ j r x y * pw μ k s x y ∂μ ∂μ

section Parts
variable {J K H : Y → Y → ℝ} (hJ : Ker J) (hK : Ker K) (hH : Ker H) {f : Y → ℝ} (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C)

/-- The open path through the middle. -/
def mid (μ : Measure Y) (J K : Y → Y → ℝ) (f : Y → ℝ) (p : Y × Y) : ℝ := ∫ y, J p.1 y * f y * K y p.2 ∂μ

include bf hJ hK in
lemma three (x y z : Y) : |J x y * f y * K y z| ≤ C := by
  have := mul_abs (mul_abs (hJ.abs x y) (bf y)) (hK.abs y z); rwa [one_mul, mul_one] at this

include bf hJ hK in
lemma mid_abs (p : Y × Y) : |mid μ J K f p| ≤ C := int_le fun y => three hJ hK bf _ _ _

include hf hJ hK in
lemma mid_meas : Measurable (mid μ J K f) := by
  refine int_meas (f := fun (p : Y × Y) y => J p.1 y * f y * K y p.2) ?_
  exact ((hJ.m (measurable_fst.comp measurable_fst) measurable_snd).mul (hf.comp measurable_snd)).mul (hK.m measurable_snd (measurable_snd.comp measurable_fst))

include hf bf hJ hK hH in
lemma part1 {L : Y → Y → ℝ} (hL : ∀ x y, L x y = ∫ z, K y z * H x z ∂μ) :
    ∫ p, mid μ J K f p * (f p.1 * H p.1 p.2) ∂(μ.prod μ) = ∫ x, ∫ y, f x * f y * J x y * L x y ∂μ ∂μ := by
  have bB : ∀ p : Y × Y, |f p.1 * H p.1 p.2| ≤ C := fun p => by have := mul_abs (bf p.1) (hH.abs p.1 p.2); rwa [mul_one] at this
  have mB : Measurable fun p : Y × Y => f p.1 * H p.1 p.2 := (hf.comp measurable_fst).mul (hH.m measurable_fst measurable_snd)
  have iA : Integrable (fun p : Y × Y => mid μ J K f p * (f p.1 * H p.1 p.2)) (μ.prod μ) := bi ((mid_meas hJ hK hf).mul mB) fun p => mul_abs (mid_abs hJ hK bf p) (bB p)
  rw [integral_prod _ iA]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mid]
  simp_rw [← integral_mul_const]
  rw [swap (C := C * C)]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [hL, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  · exact (((hJ.m measurable_const measurable_snd).mul (hf.comp measurable_snd)).mul (hK.m measurable_snd measurable_fst)).mul (measurable_const.mul (hH.m measurable_const measurable_fst))
  · exact fun z y => mul_abs (three hJ hK bf x y z) (bB (x, z))

/-- The integrand of the square. -/
def sqr (J K : Y → Y → ℝ) (f : Y → ℝ) (p q : Y × Y) : ℝ := (J p.1 q.1 * f q.1 * K q.1 p.2) * (J p.1 q.2 * f q.2 * K q.2 p.2)

include hf hJ hK in
lemma sqr_meas : Measurable (Function.uncurry (sqr J K f)) := by
  have a : Measurable fun p : (Y × Y) × (Y × Y) => p.1.1 := by fun_prop
  have b : Measurable fun p : (Y × Y) × (Y × Y) => p.1.2 := by fun_prop
  have c : Measurable fun p : (Y × Y) × (Y × Y) => p.2.1 := by fun_prop
  have e : Measurable fun p : (Y × Y) × (Y × Y) => p.2.2 := by fun_prop
  exact (((hJ.m a c).mul (hf.comp c)).mul (hK.m c b)).mul (((hJ.m a e).mul (hf.comp e)).mul (hK.m e b))

include hf bf hJ hK in
lemma part2 {J2 K2 : Y → Y → ℝ} (h1 : ∀ x y, J2 x y = ∫ z, J x z * J z y ∂μ) (h2 : ∀ x y, K2 x y = ∫ z, K x z * K z y ∂μ) :
    ∫ p, mid μ J K f p ^ 2 ∂(μ.prod μ) = ∫ x, ∫ y, f x * f y * J2 x y * K2 x y ∂μ ∂μ := by
  have mF := sqr_meas hJ hK hf
  have bF : ∀ p q, |sqr J K f p q| ≤ C * C := fun p q => mul_abs (three hJ hK bf _ _ _) (three hJ hK bf _ _ _)
  have a : ∀ p, mid μ J K f p ^ 2 = ∫ q, sqr J K f p q ∂(μ.prod μ) := fun p => by
    rw [sq]; exact (integral_prod_mul (μ := μ) (ν := μ) (fun y => J p.1 y * f y * K y p.2) (fun y => J p.1 y * f y * K y p.2)).symm
  simp_rw [a]
  have mG : Measurable fun q : Y × Y => ∫ p, sqr J K f p q ∂(μ.prod μ) := int_meas (f := fun q p => sqr J K f p q) (mF.comp measurable_swap)
  rw [swap mF bF, integral_prod _ (bi mG fun q => int_le fun p => bF p q)]
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun y' => ?_))
  simp only
  rw [h1, h2, mul_assoc (f y * f y'), ← integral_prod_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [sqr]; rw [hJ.symm y p.1, hK.symm p.2 y']; ring
end Parts

lemma part3 {ι : Type*} [Fintype ι] {m : ι → Y → ℝ} {H H2 : Y → Y → ℝ} (hH : Ker H) (h2 : ∀ x y, H2 x y = ∫ z, H x z * H z y ∂μ) (hm : ∀ c, Measurable (m c)) {C : ℝ} (bm : ∀ c x, |m c x| ≤ C) {d : ℝ} (hd : ∀ x, ∑ c, m c x ^ 2 ≤ d) :
    ∑ c, ∫ p : Y × Y, (m c p.1 * H p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ d * ∫ x, H2 x x ∂μ := by
  have iB : ∀ c, Integrable (fun p : Y × Y => (m c p.1 * H p.1 p.2) ^ 2) (μ.prod μ) := fun c => bi ((((hm c).comp measurable_fst).mul (hH.m measurable_fst measurable_snd)).pow_const 2) (C := (C * 1) * (C * 1)) fun p => by
    rw [sq]; exact mul_abs (mul_abs (bm c _) (hH.abs _ _)) (mul_abs (bm c _) (hH.abs _ _))
  have iH : Integrable (fun p : Y × Y => H p.1 p.2 * H p.2 p.1) (μ.prod μ) := bi ((hH.m measurable_fst measurable_snd).mul (hH.m measurable_snd measurable_fst)) fun p => mul_abs (hH.abs p.1 p.2) (hH.abs p.2 p.1)
  rw [← integral_finsetSum _ fun c _ => iB c]
  have e : ∫ x, H2 x x ∂μ = ∫ p : Y × Y, H p.1 p.2 * H p.2 p.1 ∂(μ.prod μ) := by
    rw [integral_prod _ iH]; simp_rw [h2]
  rw [e, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun c _ => iB c) (iH.const_mul d) fun p => ?_
  simp only [mul_pow]
  rw [← Finset.sum_mul, hH.symm p.2 p.1, ← sq]
  exact mul_le_mul_of_nonneg_right (hd _) (sq_nonneg _)

variable {ι : Type*} [Fintype ι] {j k : Y → Y → ℝ} {m : ι → Y → ℝ}

/-- **Doubling.** `r + 1` steps of `j` in a cycle of `2 (r + s + 2)` steps. -/
theorem double (hj : Ker j) (hk : Ker k) (hm : ∀ c, Measurable (m c)) {C : ℝ} (bm : ∀ c x, |m c x| ≤ C) {d : ℝ} (hd : ∀ x, ∑ c, m c x ^ 2 ≤ d) (r s : ℕ) :
    glued μ j k m r (s + 1 + (r + 1 + s)) ^ 2 ≤ glued μ j k m (r + 1 + r) (s + 1 + s) * (d * ∫ x, pw μ k (r + 1 + s + 1 + (r + 1 + s)) x x ∂μ) := by
  have J := pw_ker (μ := μ) hj r
  have K := pw_ker (μ := μ) hk s
  have H := pw_ker (μ := μ) hk (r + 1 + s)
  have bB : ∀ c (p : Y × Y), |m c p.1 * pw μ k (r + 1 + s) p.1 p.2| ≤ C := fun c p => by have := mul_abs (bm c p.1) (H.abs p.1 p.2); rwa [mul_one] at this
  have cs := schwarz (ν := μ.prod μ) (fun c => mid_meas (μ := μ) J K (hm c)) (fun c => ((hm c).comp measurable_fst).mul (H.m measurable_fst measurable_snd)) (fun c => mid_abs J K (bm c)) bB
  have hL : ∀ x y, pw μ k (s + 1 + (r + 1 + s)) x y = ∫ z, pw μ k s y z * pw μ k (r + 1 + s) x z ∂μ := fun x y => by
    rw [pw_symm hk _ x y, pw_add hk]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; rw [H.symm x z])
  have e1 := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) fun c _ => part1 J K H (hm c) (bm c) hL
  have e2 := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) fun c _ => part2 J K (hm c) (bm c) (pw_add hj r r) (pw_add hk s s)
  replace cs := cs.trans_eq (congrArg₂ (· * ·) e2 rfl)
  replace cs := (congrArg (· ^ 2) e1).symm.trans_le cs
  refine cs.trans (mul_le_mul_of_nonneg_left (part3 H (pw_add hk _ _) hm bm hd) ?_)
  rw [← e2]; exact Finset.sum_nonneg fun c _ => integral_nonneg fun p => sq_nonneg _

end YMGap.Glue
end
#print axioms YMGap.Glue.double

import YMGap.Glue
import Mathlib.MeasureTheory.Group.Integral

/-! # Closed paths and the product along a line

A closed path of `m + 1` steps has at each time a slice `x` and a group element `w`. One step has the weight `s x x' w`. If an observable depends only on the product of the group elements up to some time and on the slices at the two ends,
the integral over all paths is an integral with the kernel of steps on pairs (slice, group element). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter YMGap.Glue
noncomputable section
namespace YMGap.Paths

variable {X H : Type*} [MeasurableSpace X] [MeasurableSpace H] [Group H] [MeasurableMul₂ H] [MeasurableInv H]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure H} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- One step: a weight between 0 and 1, symmetric under reversal. -/
structure Stp (s : X → X → H → ℝ) : Prop where
  meas : Measurable fun p : (X × X) × H => s p.1.1 p.1.2 p.2
  nonneg : ∀ x y w, 0 ≤ s x y w
  le : ∀ x y w, s x y w ≤ 1
  rev : ∀ x y w, s x y w = s y x w⁻¹

/-- The kernel on pairs. -/
def jj (s : X → X → H → ℝ) (p q : X × H) : ℝ := s p.1 q.1 (p.2⁻¹ * q.2)

/-- The kernel on slices. -/
def kk (ν : Measure H) (s : X → X → H → ℝ) (x y : X) : ℝ := ∫ w, s x y w ∂ν

variable {s : X → X → H → ℝ} (hs : Stp s)

lemma Stp.abs (hs : Stp s) (x y : X) (w : H) : |s x y w| ≤ 1 := abs_le.2 ⟨by linarith [hs.nonneg x y w], hs.le x y w⟩

lemma Stp.m (hs : Stp s) {Z : Type*} [MeasurableSpace Z] {f g : Z → X} {h : Z → H} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) : Measurable fun z => s (f z) (g z) (h z) :=
  hs.meas.comp ((hf.prodMk hg).prodMk hh)

include hs in
lemma jj_ker : Ker (jj s) where
  meas := hs.m (by fun_prop) (by fun_prop) (by fun_prop)
  nonneg _ _ := hs.nonneg _ _ _
  le _ _ := hs.le _ _ _
  symm p q := by unfold jj; rw [hs.rev, mul_inv_rev, inv_inv]

include hs in
lemma kk_ker [ν.IsInvInvariant] : Ker (kk ν s) where
  meas := int_meas (f := fun (p : X × X) w => s p.1 p.2 w) hs.meas
  nonneg _ _ := integral_nonneg fun _ => hs.nonneg _ _ _
  le x y := (le_abs_self _).trans (int_le fun w => hs.abs x y w)
  symm x y := by
    unfold kk
    rw [← integral_inv_eq_self (fun w => s x y w)]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; rw [hs.rev, inv_inv])

/-- The kernel on slices, seen on pairs. -/
def up (k : X → X → ℝ) (p q : X × H) : ℝ := k p.1 q.1

lemma up_ker {k : X → X → ℝ} (h : Ker k) : Ker (up (H := H) k) := ⟨h.m (by fun_prop) (by fun_prop), fun _ _ => h.nonneg _ _, fun _ _ => h.le _ _, fun _ _ => h.symm _ _⟩

lemma up_pw {k : X → X → ℝ} (h : Ker k) (n : ℕ) : ∀ p q : X × H, pw (μ.prod ν) (up k) n p q = pw μ k n p.1 q.1 := by
  induction n with
  | zero => intro p q; rfl
  | succ n ih =>
    intro p q
    have a := pw_ker (μ := μ) h n
    show ∫ z, up k p z * pw (μ.prod ν) (up k) n z q ∂(μ.prod ν) = ∫ z, k p.1 z * pw μ k n z q.1 ∂μ
    simp_rw [ih]
    have i : Integrable (fun z : X × H => up k p z * pw μ k n z.1 q.1) (μ.prod ν) :=
      bi ((h.m measurable_const measurable_fst).mul (a.m measurable_fst measurable_const)) fun z => mul_abs (h.abs _ _) (a.abs _ _)
    rw [integral_prod _ i]
    simp [up]

include hs in
/-- The kernel on pairs does not change if both elements are multiplied on the left. -/
lemma jj_left (n : ℕ) (c : H) : ∀ p q : X × H, pw (μ.prod ν) (jj s) n (p.1, c * p.2) (q.1, c * q.2) = pw (μ.prod ν) (jj s) n p q := by
  induction n with
  | zero => intro p q; show s _ _ _ = s _ _ _; congr 1; simp only; group
  | succ n ih =>
    intro p q
    have a := pw_ker (μ := μ.prod ν) (jj_ker hs) n
    show ∫ z, jj s (p.1, c * p.2) z * pw (μ.prod ν) (jj s) n z (q.1, c * q.2) ∂(μ.prod ν) = ∫ z, jj s p z * pw (μ.prod ν) (jj s) n z q ∂(μ.prod ν)
    have i : ∀ u v : X × H, Integrable (fun z : X × H => jj s u z * pw (μ.prod ν) (jj s) n z v) (μ.prod ν) := fun u v =>
      bi (((jj_ker hs).m measurable_const measurable_id).mul (a.m measurable_id measurable_const)) fun z => mul_abs ((jj_ker hs).abs _ _) (a.abs _ _)
    rw [integral_prod _ (i _ _), integral_prod _ (i _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_mul_left_eq_self (fun w => jj s (p.1, c * p.2) (x, w) * pw (μ.prod ν) (jj s) n (x, w) (q.1, c * q.2)) c]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [ih (x, w) q]
    congr 1; unfold jj; congr 1; simp only; group

/-- The kernel of `n + 1` steps with total group element `g`. -/
def tot (μ : Measure X) (ν : Measure H) (s : X → X → H → ℝ) (n : ℕ) (x y : X) (g : H) : ℝ := pw (μ.prod ν) (jj s) n (x, 1) (y, g)

include hs in
lemma tot_eq (n : ℕ) (p q : X × H) : pw (μ.prod ν) (jj s) n p q = tot μ ν s n p.1 q.1 (p.2⁻¹ * q.2) := by
  have := jj_left (μ := μ) (ν := ν) hs n p.2⁻¹ p q
  rw [inv_mul_cancel] at this; exact this.symm

section Basic
include hs
lemma tot_m (n : ℕ) {Z : Type*} [MeasurableSpace Z] {f g : Z → X} {h : Z → H} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) : Measurable fun z => tot μ ν s n (f z) (g z) (h z) :=
  (pw_ker (jj_ker hs) n).m (hf.prodMk measurable_const) (hg.prodMk hh)

lemma tot_abs (n : ℕ) (x y : X) (g : H) : |tot μ ν s n x y g| ≤ 1 := (pw_ker (jj_ker hs) n).abs _ _

lemma tot_succ (n : ℕ) (x y : X) (g : H) : tot μ ν s (n + 1) x y g = ∫ z, ∫ w, s x z w * tot μ ν s n z y (w⁻¹ * g) ∂ν ∂μ := by
  have a := pw_ker (μ := μ.prod ν) (jj_ker hs) n
  have i : Integrable (fun z : X × H => jj s (x, 1) z * pw (μ.prod ν) (jj s) n z (y, g)) (μ.prod ν) :=
    bi (((jj_ker hs).m measurable_const measurable_id).mul (a.m measurable_id measurable_const)) fun z => mul_abs ((jj_ker hs).abs _ _) (a.abs _ _)
  show ∫ z, jj s (x, 1) z * pw (μ.prod ν) (jj s) n z (y, g) ∂(μ.prod ν) = _
  rw [integral_prod _ i]
  refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun w => ?_))
  simp only
  rw [tot_eq hs]; unfold jj; simp only; rw [inv_one, one_mul]
end Basic

/-! ## Paths -/

/-- The first factor of a product measure on sequences. -/
lemma int_cons {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ] {n : ℕ} {F : (Fin (n + 1) → Z) → ℝ} (hF : Measurable F) {C : ℝ} (b : ∀ q, |F q| ≤ C) :
    ∫ q, F q ∂(Measure.pi fun _ : Fin (n + 1) => ρ) = ∫ z, ∫ q, F (Fin.cons z q) ∂(Measure.pi fun _ : Fin n => ρ) ∂ρ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) 0).symm.integral_comp' (g := F)
  have e : ∀ p : Z × (Fin n → Z), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Z) 0).symm p = Fin.cons p.1 p.2 := fun p => by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
  simp_rw [e] at h
  have mc : Measurable fun p : Z × (Fin n → Z) => (Fin.cons p.1 p.2 : Fin (n + 1) → Z) := measurable_pi_lambda _ fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  rw [← h]
  exact integral_prod _ (bi (hF.comp mc) fun p => b _)

/-- The weight of an open path which ends in the slice `y`. -/
def wt (s : X → X → H → ℝ) : (m : ℕ) → (Fin (m + 1) → X × H) → X → ℝ
  | 0, q, y => s (q 0).1 y (q 0).2
  | m + 1, q, y => s (q 0).1 (q 1).1 (q 0).2 * wt s m (Fin.tail q) y

/-- The path at time `i`. -/
def at' (o : X × H) {n : ℕ} (q : Fin n → X × H) (i : ℕ) : X × H := if h : i < n then q ⟨i, h⟩ else o

/-- The product of the first `R` group elements. -/
def hol (o : X × H) : ℕ → {n : ℕ} → (Fin n → X × H) → H
  | 0, _, _ => 1
  | R + 1, 0, _ => 1
  | R + 1, _ + 1, q => (q 0).2 * hol o R (Fin.tail q)

lemma tail_m (n : ℕ) : Measurable (Fin.tail : (Fin (n + 1) → X × H) → Fin n → X × H) := measurable_pi_lambda _ fun i => measurable_pi_apply _

lemma hol_m (o : X × H) (R : ℕ) : ∀ n, Measurable (hol o R : (Fin n → X × H) → H) := by
  induction R with
  | zero => intro n; exact measurable_const
  | succ R ih =>
    intro n; cases n with
    | zero => exact measurable_const
    | succ n => exact (measurable_snd.comp (measurable_pi_apply 0)).mul ((ih n).comp (tail_m n))

lemma at_m (o : X × H) (n i : ℕ) : Measurable fun q : Fin n → X × H => at' o q i := by
  unfold at'; split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

lemma at_cons (o z : X × H) {n : ℕ} (q : Fin n → X × H) (i : ℕ) : at' o (Fin.cons z q : Fin (n + 1) → X × H) (i + 1) = at' o q i := by
  unfold at'
  by_cases h : i < n
  · rw [dif_pos h, dif_pos (by omega)]; rfl
  · rw [dif_neg h, dif_neg (by omega)]

section Weights
include hs
lemma wt_m (m : ℕ) : Measurable fun p : (Fin (m + 1) → X × H) × X => wt s m p.1 p.2 := by
  induction m with
  | zero => exact hs.m (by fun_prop) (by fun_prop) (by fun_prop)
  | succ m ih =>
    exact (hs.m (by fun_prop) (by fun_prop) (by fun_prop)).mul (ih.comp (((tail_m _).comp measurable_fst).prodMk measurable_snd))

lemma wt_abs (m : ℕ) : ∀ (q : Fin (m + 1) → X × H) y, |wt s m q y| ≤ 1 := by
  induction m with
  | zero => intro q y; exact hs.abs _ _ _
  | succ m ih => intro q y; have := mul_abs (hs.abs (q 0).1 (q 1).1 (q 0).2) (ih (Fin.tail q) y); rwa [one_mul] at this
end Weights

lemma cons_m {Z : Type*} [MeasurableSpace Z] {n : ℕ} {f : Z → X × H} {g : Z → Fin n → X × H} (hf : Measurable f) (hg : Measurable g) : Measurable fun z => (Fin.cons (f z) (g z) : Fin (n + 1) → X × H) :=
  measurable_pi_lambda _ fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hf
    · exact (measurable_pi_apply j).comp hg

lemma wt_cons (m : ℕ) (z z' : X × H) (q : Fin m → X × H) (y : X) : wt s (m + 1) (Fin.cons z (Fin.cons z' q)) y = s z.1 z'.1 z.2 * wt s m (Fin.cons z' q) y := rfl

/-- The integral over the paths which start in the slice `x`. -/
def pint (μ : Measure X) (ν : Measure H) (m : ℕ) (x : X) (F : (Fin (m + 1) → X × H) → ℝ) : ℝ :=
  ∫ w, ∫ q, F (Fin.cons (x, w) q) ∂(Measure.pi fun _ : Fin m => μ.prod ν) ∂ν

/-- All paths. -/
lemma pint_all (m : ℕ) {F : (Fin (m + 1) → X × H) → ℝ} (hF : Measurable F) {C : ℝ} (b : ∀ q, |F q| ≤ C) :
    ∫ q, F q ∂(Measure.pi fun _ : Fin (m + 1) => μ.prod ν) = ∫ x, pint μ ν m x F ∂μ := by
  rw [int_cons hF b]
  have m1 : Measurable fun z : X × H => ∫ q, F (Fin.cons z q) ∂(Measure.pi fun _ : Fin m => μ.prod ν) := int_meas (f := fun (z : X × H) q => F (Fin.cons z q)) (hF.comp (cons_m measurable_fst measurable_snd))
  exact integral_prod _ (bi m1 fun z => int_le fun q => b _)

/-- The first step. -/
lemma pint_succ (m : ℕ) (x : X) {F : (Fin (m + 2) → X × H) → ℝ} (hF : Measurable F) {C : ℝ} (b : ∀ q, |F q| ≤ C) :
    pint μ ν (m + 1) x F = ∫ w, ∫ z, pint μ ν m z (fun q => F (Fin.cons (x, w) q)) ∂μ ∂ν := by
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  exact pint_all (μ := μ) (ν := ν) m (F := fun q => F (Fin.cons (x, w) q)) (hF.comp (cons_m measurable_const measurable_id)) fun q => b _

/-- Two iterated integrals in the other order. -/
lemma four {A B D E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D] [MeasurableSpace E] {a : Measure A} {b : Measure B} {c : Measure D} {e : Measure E}
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure e] {f : A → B → D → E → ℝ} (hf : Measurable fun p : (A × B) × (D × E) => f p.1.1 p.1.2 p.2.1 p.2.2) {C : ℝ} (bf : ∀ x y z w, |f x y z w| ≤ C) :
    ∫ x, ∫ y, ∫ z, ∫ w, f x y z w ∂e ∂c ∂b ∂a = ∫ z, ∫ w, ∫ y, ∫ x, f x y z w ∂a ∂b ∂e ∂c := by
  have i1 : ∀ x y, ∫ z, ∫ w, f x y z w ∂e ∂c = ∫ q : D × E, f x y q.1 q.2 ∂(c.prod e) := fun x y =>
by
    have m : Measurable fun q : D × E => f x y q.1 q.2 := hf.comp ((measurable_const (a := (x, y))).prodMk measurable_id)
    exact (integral_prod (fun q : D × E => f x y q.1 q.2) (bi m fun q => bf _ _ _ _)).symm
  have i2 : ∀ z w, ∫ y, ∫ x, f x y z w ∂a ∂b = ∫ p : A × B, f p.1 p.2 z w ∂(a.prod b) := fun z w => by
    have m : Measurable fun p : A × B => f p.1 p.2 z w := hf.comp (measurable_id.prodMk (measurable_const (a := (z, w))))
    rw [integral_prod _ (bi m fun p => bf _ _ _ _)]
    exact (swap (f := fun x y => f x y z w) m fun x y => bf _ _ _ _).symm
  simp_rw [i1, i2]
  have m1 : Measurable fun p : A × B => ∫ q : D × E, f p.1 p.2 q.1 q.2 ∂(c.prod e) := int_meas (f := fun (p : A × B) (q : D × E) => f p.1 p.2 q.1 q.2) hf
  have m2 : Measurable fun q : D × E => ∫ p : A × B, f p.1 p.2 q.1 q.2 ∂(a.prod b) := int_meas (f := fun (q : D × E) (p : A × B) => f p.1 p.2 q.1 q.2) (hf.comp measurable_swap)
  have r1 := integral_prod _ (bi (ν := a.prod b) m1 fun p => int_le fun q => bf _ _ _ _)
  have r2 := integral_prod _ (bi (ν := c.prod e) m2 fun q => int_le fun p => bf _ _ _ _)
  rw [← r1, ← r2]
  exact swap (f := fun (p : A × B) (q : D × E) => f p.1 p.2 q.1 q.2) hf fun p q => bf _ _ _ _

section Eval
include hs

lemma obs_m (o : X × H) (m R : ℕ) (y : X) {Ψ : H → X → ℝ} (mΨ : Measurable (Function.uncurry Ψ)) : Measurable fun q : Fin (m + 1) → X × H => wt s m q y * Ψ (hol o R q) (at' o q R).1 := by
  have a : Measurable fun q : Fin (m + 1) → X × H => wt s m q y := (wt_m hs m).comp (measurable_id.prodMk measurable_const)
  have b : Measurable fun q : Fin (m + 1) → X × H => Ψ (hol o R q) (at' o q R).1 := mΨ.comp ((hol_m o R _).prodMk (measurable_fst.comp (at_m o _ R)))
  exact a.mul b

/-- No observable. -/
lemma plain [ν.IsInvInvariant] (m : ℕ) : ∀ x y, pint μ ν m x (fun q => wt s m q y) = pw μ (kk ν s) m x y := by
  induction m with
  | zero => intro x y; unfold pint; simp [wt, kk, pw]
  | succ m ih =>
    intro x y
    have mw : Measurable fun q : Fin (m + 2) → X × H => wt s (m + 1) q y := (wt_m hs (m + 1)).comp (measurable_id.prodMk measurable_const)
    rw [pint_succ m x mw fun q => wt_abs hs _ q y]
    have e : ∀ w z, pint μ ν m z (fun q => wt s (m + 1) (Fin.cons (x, w) q) y) = s x z w * pw μ (kk ν s) m z y := fun w z => by
      rw [← ih]; unfold pint
      simp_rw [wt_cons, integral_const_mul]
    simp_rw [e]
    have a := pw_ker (μ := μ) (kk_ker (ν := ν) hs) m
    rw [swap (C := 1 * 1) ((hs.m measurable_const measurable_snd measurable_fst).mul (a.m measurable_snd measurable_const)) fun w z => mul_abs (hs.abs _ _ _) (a.abs _ _)]
    simp_rw [integral_mul_const]; rfl

/-- **An observable of the first `R + 1` steps.** -/
lemma part [ν.IsInvInvariant] (o : X × H) (n R : ℕ) : ∀ (x y : X) {Ψ : H → X → ℝ} {C : ℝ}, Measurable (Function.uncurry Ψ) → (∀ g z, |Ψ g z| ≤ C) →
    pint μ ν (n + 1 + R) x (fun q => wt s (n + 1 + R) q y * Ψ (hol o (R + 1) q) (at' o q (R + 1)).1) = ∫ z, ∫ g, tot μ ν s R x z g * Ψ g z * pw μ (kk ν s) n z y ∂ν ∂μ := by
  have a := pw_ker (μ := μ) (kk_ker (ν := ν) hs) n
  induction R with
  | zero =>
    intro x y Ψ C mΨ bΨ
    have mF : Measurable fun q : Fin (n + 1 + 0 + 1) → X × H => wt s (n + 1 + 0) q y * Ψ (hol o (0 + 1) q) (at' o q (0 + 1)).1 :=
      obs_m hs o _ _ y mΨ
    rw [show n + 1 + 0 = n + 1 from rfl] at *
    rw [pint_succ n x mF fun q => mul_abs (wt_abs hs _ q y) (bΨ _ _)]
    have e : ∀ w z, pint μ ν n z (fun q => wt s (n + 1) (Fin.cons (x, w) q) y * Ψ (hol o (0 + 1) (Fin.cons (x, w) q : Fin (n + 2) → X × H)) (at' o (Fin.cons (x, w) q : Fin (n + 2) → X × H) (0 + 1)).1) =
        s x z w * Ψ w z * pw μ (kk ν s) n z y := fun w z => by
      rw [← plain (μ := μ) hs]; unfold pint
      have : ∀ (w' : H) (q : Fin n → X × H), wt s (n + 1) (Fin.cons (x, w) (Fin.cons (z, w') q)) y * Ψ (hol o (0 + 1) (Fin.cons (x, w) (Fin.cons (z, w') q) : Fin (n + 2) → X × H)) (at' o (Fin.cons (x, w) (Fin.cons (z, w') q) : Fin (n + 2) → X × H) (0 + 1)).1 =
          s x z w * Ψ w z * wt s n (Fin.cons (z, w') q) y := fun w' q => by
        rw [wt_cons, at_cons]
        have h1 : hol o (0 + 1) (Fin.cons (x, w) (Fin.cons (z, w') q) : Fin (n + 2) → X × H) = w := mul_one w
        have h2 : (at' o (Fin.cons (z, w') q : Fin (n + 1) → X × H) 0).1 = z := by unfold at'; rw [dif_pos (Nat.succ_pos n)]; rfl
        rw [h1, h2]; ring
      simp_rw [this, integral_const_mul]
    simp_rw [e]
    have m1 : Measurable (Function.uncurry fun (w : H) (z : X) => s x z w * Ψ w z * pw μ (kk ν s) n z y) := ((hs.m measurable_const measurable_snd measurable_fst).mul mΨ).mul (a.m measurable_snd measurable_const)
    rw [swap m1 fun w z => mul_abs (mul_abs (hs.abs _ _ _) (bΨ _ _)) (a.abs _ _)]
    refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun g => ?_))
    show _ = s x z ((1 : H)⁻¹ * g) * _ * _
    rw [inv_one, one_mul]
  | succ R ih =>
    intro x y Ψ C mΨ bΨ
    have mF : Measurable fun q : Fin (n + 1 + (R + 1) + 1) → X × H => wt s (n + 1 + (R + 1)) q y * Ψ (hol o (R + 1 + 1) q) (at' o q (R + 1 + 1)).1 :=
      obs_m hs o _ _ y mΨ
    have st := pint_succ (μ := μ) (ν := ν) (n + 1 + R) x mF fun q => mul_abs (wt_abs hs _ q y) (bΨ _ _)
    refine st.trans ?_
    have e : ∀ w z, pint μ ν (n + 1 + R) z (fun q => wt s (n + 1 + (R + 1)) (Fin.cons (x, w) q) y * Ψ (hol o (R + 1 + 1) (Fin.cons (x, w) q : Fin (n + 1 + R + 2) → X × H)) (at' o (Fin.cons (x, w) q : Fin (n + 1 + R + 2) → X × H) (R + 1 + 1)).1) =
        ∫ u, ∫ g, s x z w * (tot μ ν s R z u (w⁻¹ * g) * Ψ g u * pw μ (kk ν s) n u y) ∂ν ∂μ := fun w z => by
      have h := ih z y (Ψ := fun g u => Ψ (w * g) u) (mΨ.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)) fun g u => bΨ _ _
      have t : ∫ u, ∫ g, s x z w * (tot μ ν s R z u (w⁻¹ * g) * Ψ g u * pw μ (kk ν s) n u y) ∂ν ∂μ = s x z w * ∫ u, ∫ g, tot μ ν s R z u g * Ψ (w * g) u * pw μ (kk ν s) n u y ∂ν ∂μ := by
        simp_rw [integral_const_mul]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        rw [← integral_mul_left_eq_self (fun g => tot μ ν s R z u (w⁻¹ * g) * Ψ g u * pw μ (kk ν s) n u y) w]
        simp_rw [inv_mul_cancel_left]
      rw [t, ← h]; unfold pint
      simp_rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w' => integral_congr_ae (Eventually.of_forall fun q => ?_))
      simp only
      rw [at_cons, ← mul_assoc]; rfl
    simp_rw [e]
    have mT : Measurable fun p : (H × X) × (X × H) => s x p.1.2 p.1.1 * (tot μ ν s R p.1.2 p.2.1 (p.1.1⁻¹ * p.2.2) * Ψ p.2.2 p.2.1 * pw μ (kk ν s) n p.2.1 y) :=
      (hs.m measurable_const (by fun_prop) (by fun_prop)).mul (((tot_m hs R (by fun_prop) (by fun_prop) (by fun_prop)).mul (mΨ.comp (by fun_prop : Measurable fun p : (H × X) × (X × H) => (p.2.2, p.2.1)))).mul (a.m (by fun_prop) measurable_const))
    have bT : ∀ w z u g, |s x z w * (tot μ ν s R z u (w⁻¹ * g) * Ψ g u * pw μ (kk ν s) n u y)| ≤ 1 * (1 * C * 1) := fun w z u g => mul_abs (hs.abs _ _ _) (mul_abs (mul_abs (tot_abs hs _ _ _ _) (bΨ _ _)) (a.abs _ _))
    rw [four mT bT]
    refine integral_congr_ae (Eventually.of_forall fun u => integral_congr_ae (Eventually.of_forall fun g => ?_))
    simp only
    rw [tot_succ hs, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← integral_mul_const, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)

/-- **An observable of all steps.** -/
lemma whole (o : X × H) (m : ℕ) : ∀ (x y : X) {Ψ : H → ℝ} {C : ℝ}, Measurable Ψ → (∀ g, |Ψ g| ≤ C) →
    pint μ ν m x (fun q => wt s m q y * Ψ (hol o (m + 1) q)) = ∫ g, tot μ ν s m x y g * Ψ g ∂ν := by
  induction m with
  | zero =>
    intro x y Ψ C mΨ bΨ
    unfold pint
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have h1 : ∀ q : Fin 0 → X × H, hol o (0 + 1) (Fin.cons (x, w) q : Fin 1 → X × H) = w := fun q => mul_one w
    have h2 : ∀ q : Fin 0 → X × H, wt s 0 (Fin.cons (x, w) q : Fin 1 → X × H) y = s x y w := fun q => rfl
    simp only [h1, h2]
    show _ = s x y ((1 : H)⁻¹ * w) * _
    simp
  | succ m ih =>
    intro x y Ψ C mΨ bΨ
    have mF : Measurable fun q : Fin (m + 2) → X × H => wt s (m + 1) q y * Ψ (hol o (m + 1 + 1) q) := obs_m hs o (m + 1) (m + 1 + 1) y (Ψ := fun g _ => Ψ g) (mΨ.comp measurable_fst)
    rw [pint_succ m x mF fun q => mul_abs (wt_abs hs _ q y) (bΨ _)]
    have e : ∀ w z, pint μ ν m z (fun q => wt s (m + 1) (Fin.cons (x, w) q) y * Ψ (hol o (m + 1 + 1) (Fin.cons (x, w) q : Fin (m + 2) → X × H))) = ∫ _ : X, ∫ g, s x z w * (tot μ ν s m z y (w⁻¹ * g) * Ψ g) ∂ν ∂μ := fun w z => by
      have h := ih z y (Ψ := fun g => Ψ (w * g)) (mΨ.comp (measurable_const.mul measurable_id)) fun g => bΨ _
      have t : ∫ g, s x z w * (tot μ ν s m z y (w⁻¹ * g) * Ψ g) ∂ν = s x z w * ∫ g, tot μ ν s m z y g * Ψ (w * g) ∂ν := by
        rw [integral_const_mul, ← integral_mul_left_eq_self (fun g => tot μ ν s m z y (w⁻¹ * g) * Ψ g) w]
        simp_rw [inv_mul_cancel_left]
      rw [t, ← h, integral_const, probReal_univ, one_smul]; unfold pint
      simp_rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w' => integral_congr_ae (Eventually.of_forall fun q => ?_))
      simp only
      rw [← mul_assoc]; rfl
    simp_rw [e]
    have mT : Measurable fun p : (H × X) × (X × H) => s x p.1.2 p.1.1 * (tot μ ν s m p.1.2 y (p.1.1⁻¹ * p.2.2) * Ψ p.2.2) :=
      (hs.m measurable_const (by fun_prop) (by fun_prop)).mul ((tot_m hs m (by fun_prop) measurable_const (by fun_prop)).mul (mΨ.comp (by fun_prop)))
    rw [four (f := fun w z (_ : X) g => s x z w * (tot μ ν s m z y (w⁻¹ * g) * Ψ g)) mT fun w z _ g => mul_abs (hs.abs _ _ _) (mul_abs (tot_abs hs _ _ _ _) (bΨ _)), integral_const, probReal_univ, one_smul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [tot_succ hs, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
end Eval
end YMGap.Paths
end
#print axioms YMGap.Paths.part
#print axioms YMGap.Paths.whole

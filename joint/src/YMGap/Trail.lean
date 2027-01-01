import YMGap.Paths
import YangMillsMassGap.R5_Partition

/-! # Lines on the lattice and the paths of slices

The product of the links along a line in time is the product of the group elements of a path, and the Wilson weight is the weight of the path. -/

set_option autoImplicit false
set_option maxHeartbeats 40000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Paths YMGap.Glue
noncomputable section
namespace YMGap.Trail

variable {d : ℕ} {G : UGroup d}

section General
variable {X : Type} [Lattice4D X]

/-- The end of the line of `R` links from `x` in direction `μ`. -/
def walk (x : X) (μ : Fin 4) : ℕ → X
  | 0 => x
  | R + 1 => walk (Lattice4D.shift x μ) μ R

/-- The product of the links along that line. -/
def run (U : GaugeConfig G X) (x : X) (μ : Fin 4) : ℕ → G.carrier
  | 0 => 1
  | R + 1 => U ⟨x, μ⟩ * run U (Lattice4D.shift x μ) μ R

/-- The product of the links around a rectangle with `a` links in direction `μ` and `b` links in direction `ν`. -/
def loop (U : GaugeConfig G X) (x : X) (μ ν : Fin 4) (a b : ℕ) : G.carrier :=
  run U x μ a * run U (walk x μ a) ν b * (run U (walk x ν b) μ a)⁻¹ * (run U x ν b)⁻¹
end General

variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

/-- The end of a line in a slice. -/
def swalk (y : SSite S) (k : Fin 3) : ℕ → SSite S
  | 0 => y
  | b + 1 => swalk (sshift y k) k b

/-- The product along a line in a slice. -/
def srun (V : SConfigG G S) (y : SSite S) (k : Fin 3) : ℕ → G.carrier
  | 0 => 1
  | b + 1 => V (y, k) * srun V (sshift y k) k b

/-- The weight of one step. -/
def sk (β : ℝ) (v v' : SConfigG G S) (w : TConfigG G S) : ℝ := Real.exp (-(β / 2) * sActionG G v) * Real.exp (-(β / 2) * sActionG G v') * Real.exp (-β * tAction v v' w)

lemma sk_stp (hβ : 0 ≤ β) : Stp (sk (G := G) (S := S) β) where
  meas := by
    have a : Measurable fun v : SConfigG G S => Real.exp (-(β / 2) * sActionG G v) := (Real.continuous_exp.comp (continuous_const.mul continuous_sAction)).measurable
    have b : Measurable fun p : (SConfigG G S × SConfigG G S) × TConfigG G S => Real.exp (-β * tAction p.1.1 p.1.2 p.2) := (Real.continuous_exp.comp (continuous_const.mul continuous_tAction_full)).measurable
    exact ((a.comp (measurable_fst.comp measurable_fst)).mul (a.comp (measurable_snd.comp measurable_fst))).mul b
  nonneg _ _ _ := by unfold sk; positivity
  le x y w := by
    unfold sk
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have h1 := mul_nonneg hβ (sAction_nonneg x); have h2 := mul_nonneg hβ (sAction_nonneg y); have h3 := mul_nonneg hβ (tAction_nonneg x y w)
    linarith
  rev x y w := by
    have e : tAction x y w = tAction y x w⁻¹ := by
      unfold tAction
      refine Finset.sum_congr rfl fun q _ => ?_
      have h := tTerm_inv y x w q
      exact h.symm
    unfold sk; rw [e]; ring

lemma sk_kk (x y : SConfigG G S) : kk (tHaarG G (S := S)) (sk β) x y = kernel β x y := by
  unfold kk sk kernel; rw [integral_const_mul]

instance : (tHaarG G (S := S)).IsMulLeftInvariant := by unfold tHaarG; infer_instance
instance : (tHaarG G (S := S)).IsInvInvariant := by unfold tHaarG; infer_instance

section Config
variable {m : ℕ}

/-- The path of slices of a configuration. -/
def path (U : GaugeConfig G (RTorus (m + 1) S)) (t : Fin (m + 1)) : SConfigG G S × TConfigG G S := (sliceV U t, sliceW U t)

lemma path_pres : MeasurePreserving (path (m := m) (S := S)) (haarConfigG G (Site := RTorus (m + 1) S)) (Measure.pi fun _ : Fin (m + 1) => (sHaarG G (S := S)).prod (tHaarG G (S := S))) := by
  have h1 : MeasurePreserving (slicesG G (n := m + 1) (S := S)) (haarConfigG G (Site := RTorus (m + 1) S)) _ := ⟨measurable_slices, haarConfig_map_slices⟩
  exact (measurePreserving_arrowProdEquivProdArrow (SConfigG G S) (TConfigG G S) (Fin (m + 1)) (fun _ => sHaarG G (S := S)) (fun _ => tHaarG G (S := S))).symm.comp h1

/-- The weight of a path as a product. -/
lemma wt_prod {X H : Type*} (s : X → X → H → ℝ) (m : ℕ) : ∀ (q : Fin (m + 1) → X × H) (y : X), wt s m q y = (∏ i : Fin m, s (q i.castSucc).1 (q i.succ).1 (q i.castSucc).2) * s (q (Fin.last m)).1 y (q (Fin.last m)).2 := by
  induction m with
  | zero => intro q y; simp [wt]
  | succ m ih =>
    intro q y
    show s (q 0).1 (q 1).1 (q 0).2 * wt s m (Fin.tail q) y = _
    rw [ih, Fin.prod_univ_succ, ← mul_assoc]; rfl

lemma wt_cyc {X H : Type*} (s : X → X → H → ℝ) (m : ℕ) (q : Fin (m + 1) → X × H) : wt s m q (q 0).1 = ∏ t : Fin (m + 1), s (q t).1 (q (t + 1)).1 (q t).2 := by
  rw [wt_prod, Fin.prod_univ_castSucc, Fin.last_add_one]
  simp_rw [Fin.coeSucc_eq_succ]

lemma wt_zmod {X H : Type*} (s : X → X → H → ℝ) (m : ℕ) (V : ZMod (m + 1) → X) (Q : ZMod (m + 1) → H) : wt s m (fun t : Fin (m + 1) => (V t, Q t)) (V (0 : Fin (m + 1))) = ∏ t : ZMod (m + 1), s (V t) (V (t + 1)) (Q t) :=
  wt_cyc s m fun t : Fin (m + 1) => (V t, Q t)

lemma sk_prod {n : ℕ} [NeZero n] (V : ZMod n → SConfigG G S) (Q : ZMod n → TConfigG G S) : ∏ t, sk β (V t) (V (t + 1)) (Q t) = sliceWeightG G β (V, Q) := by
  unfold sliceWeightG sk
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum]
  congr 1
  have e : ∑ t, sActionG G (V (t + 1)) = ∑ t, sActionG G (V t) := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun t => sActionG G (V t)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, e]
  simp only [Finset.sum_add_distrib]
  ring

lemma boltz_wt (U : GaugeConfig G (RTorus (m + 1) S)) : boltz β U = wt (sk β) m (path U) (path U 0).1 :=
  ((boltz_eq_sliceWeight β U).trans (sk_prod (sliceV U) (sliceW U)).symm).trans (wt_zmod (sk β) m (sliceV U) (sliceW U)).symm

lemma walk_space (t : ZMod (m + 1)) (k : Fin 3) (b : ℕ) : ∀ y : SSite S, walk ((t, y) : RTorus (m + 1) S) k.succ b = (t, swalk y k b) := by
  induction b with
  | zero => intro y; rfl
  | succ b ih => intro y; exact ih (sshift y k)

lemma walk_time (y : SSite S) (R : ℕ) : ∀ i : ℕ, walk (((i : ZMod (m + 1)), y) : RTorus (m + 1) S) 0 R = (((i + R : ℕ) : ZMod (m + 1)), y) := by
  induction R with
  | zero => intro i; rfl
  | succ R ih =>
    intro i
    have h := ih (i + 1)
    rw [show i + 1 + R = i + (R + 1) by omega] at h
    rw [← h]; push_cast; rfl

lemma run_space (U : GaugeConfig G (RTorus (m + 1) S)) (t : ZMod (m + 1)) (k : Fin 3) (b : ℕ) : ∀ y : SSite S, run U ((t, y) : RTorus (m + 1) S) k.succ b = srun (sliceV U t) y k b := by
  induction b with
  | zero => intro y; rfl
  | succ b ih => intro y; exact congrArg (U ⟨(t, y), k.succ⟩ * ·) (ih (sshift y k))

/-- A product over the first numbers. -/
def pr {H : Type*} [Group H] (f : ℕ → H) : ℕ → H
  | 0 => 1
  | R + 1 => f 0 * pr (fun i => f (i + 1)) R

lemma at_path (o : SConfigG G S × TConfigG G S) (U : GaugeConfig G (RTorus (m + 1) S)) {i : ℕ} (h : i < m + 1) : at' o (path U) i = (sliceV U (i : ZMod (m + 1)), sliceW U (i : ZMod (m + 1))) := by
  have e : (show ZMod (m + 1) from (⟨i, h⟩ : Fin (m + 1))) = (i : ZMod (m + 1)) := ZMod.val_injective _ (by rw [ZMod.val_natCast_of_lt h]; rfl)
  unfold at'
  rw [dif_pos h, ← e]; rfl

lemma hol_pr (o : SConfigG G S × TConfigG G S) (y : SSite S) (R : ℕ) : ∀ {n : ℕ} (q : Fin n → SConfigG G S × TConfigG G S), R ≤ n → hol o R q y = pr (fun i => (at' o q i).2 y) R := by
  induction R with
  | zero => intro n q _; cases n <;> rfl
  | succ R ih =>
    intro n q h
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show (q 0).2 y * hol o R (Fin.tail q) y = _
    rw [ih (Fin.tail q) (by omega)]
    show _ = (at' o q 0).2 y * pr (fun i => (at' o q (i + 1)).2 y) R
    have a : ∀ i, at' o q (i + 1) = at' o (Fin.tail q) i := fun i => by
      have := at_cons o (q 0) (Fin.tail q) i; rwa [Fin.cons_self_tail] at this
    simp_rw [a]
    congr 1

lemma run_time (o : SConfigG G S × TConfigG G S) (U : GaugeConfig G (RTorus (m + 1) S)) (y : SSite S) (R : ℕ) : ∀ i : ℕ, i + R ≤ m + 1 →
    run U (((i : ZMod (m + 1)), y) : RTorus (m + 1) S) 0 R = pr (fun j => (at' o (path U) (i + j)).2 y) R := by
  induction R with
  | zero => intro i _; rfl
  | succ R ih =>
    intro i h
    have a := ih (i + 1) (by omega)
    show U ⟨((i : ZMod (m + 1)), y), 0⟩ * run U ((((i : ZMod (m + 1)) + 1), y) : RTorus (m + 1) S) 0 R = (at' o (path U) (i + 0)).2 y * pr (fun j => (at' o (path U) (i + (j + 1))).2 y) R
    have b : ((i : ZMod (m + 1)) + 1) = ((i + 1 : ℕ) : ZMod (m + 1)) := by push_cast; rfl
    rw [b, a, add_zero, at_path o U (by omega)]
    have c : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    simp_rw [c]; rfl

lemma run_hol (o : SConfigG G S × TConfigG G S) (U : GaugeConfig G (RTorus (m + 1) S)) (y : SSite S) {R : ℕ} (h : R ≤ m + 1) : run U ((0, y) : RTorus (m + 1) S) 0 R = hol o R (path U) y := by
  rw [hol_pr o y R _ h]
  have := run_time o U y R 0 (by omega)
  simpa using this

/-- The integral of an observable of the path. -/
lemma path_int {F : (Fin (m + 1) → SConfigG G S × TConfigG G S) → ℝ} (hF : Measurable F) : ∫ U, F (path U) ∂(haarConfigG G (Site := RTorus (m + 1) S)) = ∫ q, F q ∂(Measure.pi fun _ : Fin (m + 1) => (sHaarG G (S := S)).prod (tHaarG G (S := S))) := by
  have h := path_pres (G := G) (S := S) (m := m)
  rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hF.aestronglyMeasurable).symm
end Config
end YMGap.Trail
end
#print axioms YMGap.Trail.boltz_wt
#print axioms YMGap.Trail.run_hol
#print axioms YMGap.Trail.path_int

import YMGap.Forget
import YMGap.Overlap

/-! # A window in time

Integrate the lattice weight over the links strictly inside a window of `D` time steps. The result is a power of the transfer kernel between the two slices at the ends, times a part that
depends on the links outside. So for two configurations the later halves can be exchanged at a small cost if the kernel forgets. -/

set_option autoImplicit false
open MeasureTheory Filter Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.TwoTime YMGap.BoxAvg YMGap.Overlap
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Between

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {n : ℕ} [NeZero n] {β : ℝ}

section Path

/-- The slices of a path from `x` to `y` with the values of `V` between. -/
@[irreducible] def z (s : ZMod n) (M : ℕ) (x y : SConfigG G S) (V : ZMod n → SConfigG G S) (j : ℕ) : SConfigG G S := if j = 0 then x else if j < M then V (s + j) else y

lemma z_cont (s : ZMod n) (M j : ℕ) : Continuous fun p : (SConfigG G S × SConfigG G S) × (ZMod n → SConfigG G S) => z s M p.1.1 p.1.2 p.2 j := by
  unfold z; split_ifs <;> fun_prop

lemma cast_inj (s : ZMod n) {i j : ℕ} (hi : i < n) (hj : j < n) (h : s + (i : ZMod n) = s + j) : i = j := by
  have := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this

/-- The product of the kernels along a path of `M + 1` steps. -/
@[irreducible] def pk (β : ℝ) (s : ZMod n) (M : ℕ) (x y : SConfigG G S) (V : ZMod n → SConfigG G S) : ℝ :=
  ∏ j ∈ Finset.range (M + 1), kernel β (z s (M + 1) x y V j) (z s (M + 1) x y V (j + 1))

lemma pk_cont (hβ : 0 ≤ β) (s : ZMod n) (M : ℕ) (x : SConfigG G S) : Continuous fun p : SConfigG G S × (ZMod n → SConfigG G S) => pk β s M x p.1 p.2 := by
  unfold pk
  refine continuous_finsetProd _ fun j _ => ?_
  have h1 := (z_cont (G := G) (S := S) s (M + 1) j).comp (show Continuous fun p : SConfigG G S × (ZMod n → SConfigG G S) => ((x, p.1), p.2) by fun_prop)
  have h2 := (z_cont (G := G) (S := S) s (M + 1) (j + 1)).comp (show Continuous fun p : SConfigG G S × (ZMod n → SConfigG G S) => ((x, p.1), p.2) by fun_prop)
  have h3 := (continuous_kernel (G := G) (S := S) hβ).comp (h1.prodMk h2)
  simpa only [Function.comp_def] using h3

/-- The same, with one more kernel. -/
@[irreducible] def pq (β : ℝ) (s : ZMod n) (M : ℕ) (x y a : SConfigG G S) (V : ZMod n → SConfigG G S) : ℝ := pk β s M x a V * kernel β a y

lemma pq_cont (hβ : 0 ≤ β) (s : ZMod n) (M : ℕ) (x y : SConfigG G S) : Continuous fun p : SConfigG G S × (ZMod n → SConfigG G S) => pq β s M x y p.1 p.2 := by
  unfold pq
  have h1 := (continuous_kernel (G := G) (S := S) hβ).comp (show Continuous fun p : SConfigG G S × (ZMod n → SConfigG G S) => (p.1, y) by fun_prop)
  exact (pk_cont hβ s M x).mul h1

lemma z_step (s : ZMod n) (M : ℕ) (x y : SConfigG G S) (V : ZMod n → SConfigG G S) {j : ℕ} (hj : j ≤ M + 1) :
    z s (M + 1 + 1) x y V j = z s (M + 1) x (V (s + ((M + 1 : ℕ) : ZMod n))) V j := by
  unfold z
  by_cases h0 : j = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, if_pos (by omega)]
    split_ifs with h1
    · rfl
    · rw [show j = M + 1 by omega]

lemma pk_succ (s : ZMod n) (M : ℕ) (x y : SConfigG G S) (V : ZMod n → SConfigG G S) :
    pk β s (M + 1) x y V = pq β s M x y (V (s + ((M + 1 : ℕ) : ZMod n))) V := by
  have a : z s (M + 1 + 1) x y V (M + 1) = V (s + ((M + 1 : ℕ) : ZMod n)) := by unfold z; rw [if_neg (by omega), if_pos (by omega)]
  have b : z s (M + 1 + 1) x y V (M + 1 + 1) = y := by unfold z; rw [if_neg (by omega), if_neg (by omega)]
  have c : ∏ j ∈ Finset.range (M + 1), kernel β (z s (M + 1 + 1) x y V j) (z s (M + 1 + 1) x y V (j + 1)) =
      ∏ j ∈ Finset.range (M + 1), kernel β (z s (M + 1) x (V (s + ((M + 1 : ℕ) : ZMod n))) V j) (z s (M + 1) x (V (s + ((M + 1 : ℕ) : ZMod n))) V (j + 1)) :=
    Finset.prod_congr rfl fun j hj => by have := Finset.mem_range.1 hj; rw [z_step s M x y V (by omega), z_step s M x y V (by omega)]
  unfold pq pk
  rw [Finset.prod_range_succ, c, a, b]

lemma pk_keep (s : ZMod n) (M : ℕ) (hM : M + 1 < n) (x a : SConfigG G S) (U V : ZMod n → SConfigG G S) :
    pk β s M x a (gl {s + ((M + 1 : ℕ) : ZMod n)} U V) = pk β s M x a U := by
  unfold pk
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have zz : ∀ j, j ≤ M + 1 → z s (M + 1) x a (gl {s + ((M + 1 : ℕ) : ZMod n)} U V) j = z s (M + 1) x a U j := fun j hj => by
    unfold z
    split_ifs with h0 h1
    · rfl
    · exact gl_out (fun h => by
        have := cast_inj s (by omega) (by omega) (show s + (j : ZMod n) = s + ((M + 1 : ℕ) : ZMod n) from h)
        omega) U V
    · rfl
  rw [zz j (by omega), zz (j + 1) (by omega)]

lemma eval_int (c : ZMod n) {g : SConfigG G S → ℝ} (hg : Measurable g) :
    ∫ V, g (V c) ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) = ∫ a, g a ∂(sHaarG G (S := S)) := by
  have ev := measurePreserving_eval (fun _ : ZMod n => sHaarG G (S := S)) c
  have h := integral_map (μ := Measure.pi fun _ : ZMod n => sHaarG G (S := S)) ev.measurable.aemeasurable (f := g) (by rw [ev.map_eq]; exact hg.aestronglyMeasurable)
  rw [ev.map_eq] at h
  exact h.symm

/-- One slice, integrated last. -/
lemma last_slice (c : ZMod n) {p : SConfigG G S → (ZMod n → SConfigG G S) → ℝ} (hp : Continuous fun q : SConfigG G S × (ZMod n → SConfigG G S) => p q.1 q.2)
    (keep : ∀ a U V, p a (gl {c} U V) = p a U) :
    ∫ V, p (V c) V ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) =
      ∫ V, ∫ U, p (V c) U ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) := by
  have F1 : Continuous fun V : ZMod n → SConfigG G S => p (V c) V :=
    hp.comp (show Continuous fun V : ZMod n → SConfigG G S => (V c, V) from (continuous_apply c).prodMk continuous_id)
  rw [← glue_int (sHaarG G (S := S)) {c} F1]
  have e2 : ∀ U V : ZMod n → SConfigG G S, p (gl {c} U V c) (gl {c} U V) = p (V c) U := fun U V => by
    rw [keep, gl_in (Set.mem_singleton c)]
  simp_rw [e2]
  have F2 : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → SConfigG G S) => p (q.2 c) q.1 :=
    hp.comp (show Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → SConfigG G S) => (q.2 c, q.1) by fun_prop)
  exact integral_integral_swap (f := fun (U V : ZMod n → SConfigG G S) => p (V c) U) (int_cont _ F2)

/-- **The slices between the ends give a power of the kernel.** -/
lemma path (hβ : 0 ≤ β) (s : ZMod n) (M : ℕ) (hM : M < n) (x y : SConfigG G S) :
    ∫ V, pk β s M x y V ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) = kpowG G β M (x, y) := by
  induction M generalizing x y with
  | zero => simp [pk, z]; rfl
  | succ M ih =>
    have K : ∀ (a : SConfigG G S) (U V : ZMod n → SConfigG G S), pq β s M x y a (gl {s + ((M + 1 : ℕ) : ZMod n)} U V) = pq β s M x y a U := fun a U V => by
      unfold pq; rw [pk_keep s M hM]
    have I : ∀ a : SConfigG G S, ∫ U, pq β s M x y a U ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) = kernel β y a * kpowG G β M (a, x) := fun a => by
      unfold pq; rw [integral_mul_const, ih (by omega), kpow_symm hβ M x a, kernel_symm β a y, mul_comm]
    simp_rw [pk_succ]
    rw [last_slice (s + ((M + 1 : ℕ) : ZMod n)) (pq_cont hβ s M x y) K]
    simp_rw [I]
    have g := (row_meas (G := G) (S := S) β y).mul (col_meas (G := G) (S := S) β M x)
    have h := eval_int (s + ((M + 1 : ℕ) : ZMod n)) g
    rw [kpow_symm hβ (M + 1) x y]
    exact h

end Path

/-- The product over all times, counted from `s`. -/
lemma prod_from (s : ZMod n) (g : ZMod n → ℝ) : ∏ t, g t = ∏ j ∈ Finset.range n, g (s + (j : ZMod n)) := by
  refine (Finset.prod_bij (fun (j : ℕ) _ => s + (j : ZMod n)) (fun _ _ => Finset.mem_univ _) (fun i hi j hj h => cast_inj s (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h)
    (fun t _ => ⟨(t - s).val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩) fun _ _ => rfl).symm
  rw [ZMod.natCast_zmod_val]; ring

/-- The links strictly inside the window of `D` steps from `s`. -/
def inside (s : ZMod n) (D : ℕ) : Set (Link (RTorus n S)) := {e | (e.site.1 - s).val < D ∧ (e.dir = 0 ∨ 0 < (e.site.1 - s).val)}

/-- The factor of one time step. -/
def fac (β : ℝ) (v v' : SConfigG G S) (w : TConfigG G S) : ℝ := Real.exp (-β * sActionG G v) * Real.exp (-β * tAction v v' w)

lemma fac_pos (v v' : SConfigG G S) (w : TConfigG G S) : 0 < fac β v v' w := by unfold fac; positivity

lemma boltz_prod (U : GaugeConfig G (RTorus n S)) : boltz β U = ∏ t, fac β (sliceV U t) (sliceV U (t + 1)) (sliceW U t) := by
  rw [boltz_eq_sliceWeight]
  unfold sliceWeightG fac
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => by simp only [slicesG]; ring

/-- What the links outside the window contribute. -/
def outer (β : ℝ) (s : ZMod n) (D : ℕ) (U : GaugeConfig G (RTorus n S)) : ℝ :=
  Real.exp (-(β / 2) * sActionG G (sliceV U s)) * Real.exp (β / 2 * sActionG G (sliceV U (s + (D : ZMod n)))) *
    ∏ j ∈ Finset.Ico D n, fac β (sliceV U (s + (j : ZMod n))) (sliceV U (s + (j : ZMod n) + 1)) (sliceW U (s + (j : ZMod n)))

lemma outer_pos (s : ZMod n) (D : ℕ) (U : GaugeConfig G (RTorus n S)) : 0 < outer β s D U := by
  unfold outer; exact mul_pos (by positivity) (Finset.prod_pos fun _ _ => fac_pos _ _ _)

lemma val_from (s : ZMod n) {j : ℕ} (hj : j < n) : (s + (j : ZMod n) - s).val = j := by
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hj]

/-- **The window.** -/
theorem window (hβ : 0 ≤ β) (s : ZMod n) {M : ℕ} (hM : M + 1 < n) (U : GaugeConfig G (RTorus n S)) :
    ∫ V, boltz β (gl (inside (n := n) (S := S) s (M + 1)) U V) ∂(Measure.pi fun _ => haarG G) =
      outer β s (M + 1) U * kpowG G β M (sliceV U s, sliceV U (s + ((M + 1 : ℕ) : ZMod n))) := by
  classical
  set D := M + 1 with hD
  let x : (ZMod n → SConfigG G S) → ZMod n → SConfigG G S := fun V t => if (t - s).val < D ∧ 0 < (t - s).val then V t else sliceV U t
  let y : (ZMod n → TConfigG G S) → ZMod n → TConfigG G S := fun W t => if (t - s).val < D then W t else sliceW U t
  have sv : ∀ V : GaugeConfig G (RTorus n S), sliceV (gl (inside (n := n) (S := S) s D) U V) = x (sliceV V) := fun V => by
    funext t e
    by_cases h : (t - s).val < D ∧ 0 < (t - s).val
    · simp only [x, if_pos h]
      exact gl_in (show (⟨site t e.1, e.2.succ⟩ : Link (RTorus n S)) ∈ inside s D from ⟨h.1, Or.inr h.2⟩) U V
    · simp only [x, if_neg h]
      exact gl_out (fun h2 : (⟨site t e.1, e.2.succ⟩ : Link (RTorus n S)) ∈ inside s D => h ⟨h2.1, h2.2.resolve_left (Fin.succ_ne_zero _)⟩) U V
  have sw : ∀ V : GaugeConfig G (RTorus n S), sliceW (gl (inside (n := n) (S := S) s D) U V) = y (sliceW V) := fun V => by
    funext t e
    by_cases h : (t - s).val < D
    · simp only [y, if_pos h]
      exact gl_in (show (⟨site t e, 0⟩ : Link (RTorus n S)) ∈ inside s D from ⟨h, Or.inl rfl⟩) U V
    · simp only [y, if_neg h]
      exact gl_out (fun h2 : (⟨site t e, 0⟩ : Link (RTorus n S)) ∈ inside s D => h h2.1) U V
  let Φ : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) → ℝ := fun q => sliceWeightG G β (x q.1, y q.2)
  have xc : Continuous x := continuous_pi fun t => by simp only [x]; split_ifs <;> fun_prop
  have yc : Continuous y := continuous_pi fun t => by simp only [y]; split_ifs <;> fun_prop
  have Φc : Continuous Φ := (continuous_sliceWeight β).comp ((xc.comp continuous_fst).prodMk (yc.comp continuous_snd))
  have e1 : ∫ V, boltz β (gl (inside (n := n) (S := S) s D) U V) ∂(Measure.pi fun _ => haarG G) =
      ∫ V, ∫ W, Φ (V, W) ∂(Measure.pi fun _ : ZMod n => tHaarG G (S := S)) ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) := by
    have h := integral_map (μ := haarConfigG G (Site := RTorus n S)) measurable_slices.aemeasurable Φc.measurable.aestronglyMeasurable
    rw [haarConfig_map_slices] at h
    rw [← integral_prod _ (int_cont _ Φc), h]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only
    rw [boltz_eq_sliceWeight]
    show sliceWeightG G β (sliceV _, sliceW _) = _
    rw [sv, sw]; rfl
  have e2 : ∀ V, ∫ W, Φ (V, W) ∂(Measure.pi fun _ : ZMod n => tHaarG G (S := S)) =
      ∏ t, ∫ w, fac β (x V t) (x V (t + 1)) (if (t - s).val < D then w else sliceW U t) ∂(tHaarG G (S := S)) := fun V => by
    rw [← integral_fintype_prod_eq_prod (fun (t : ZMod n) w => fac β (x V t) (x V (t + 1)) (if (t - s).val < D then w else sliceW U t))]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    simp only [Φ, sliceWeightG, fac]
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by simp only [y]; ring
  have zx : ∀ V j, j ≤ D → x V (s + (j : ZMod n)) = z s D (sliceV U s) (sliceV U (s + (D : ZMod n))) V j := fun V j hj => by
    simp only [x, z, val_from s (show j < n by omega)]
    by_cases h0 : j = 0
    · subst h0; simp
    · rw [if_neg h0]
      by_cases h1 : j < D
      · rw [if_pos ⟨h1, Nat.pos_of_ne_zero h0⟩, if_pos h1]
      · rw [if_neg fun h => h1 h.1, if_neg h1, show j = D by omega]
  have xo : ∀ V j, D ≤ j → j < n → x V (s + (j : ZMod n)) = sliceV U (s + (j : ZMod n)) := fun V j h1 h2 => by
    simp only [x, val_from s h2]; rw [if_neg fun h => by omega]
  have xo' : ∀ V j, D ≤ j → j < n → x V (s + (j : ZMod n) + 1) = sliceV U (s + (j : ZMod n) + 1) := fun V j h1 h2 => by
    rw [show s + (j : ZMod n) + 1 = s + ((j + 1 : ℕ) : ZMod n) by push_cast; ring]
    rcases Nat.lt_or_ge (j + 1) n with h3 | h3
    · exact xo V (j + 1) (by omega) h3
    · have : ((j + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by rw [show j + 1 = n by omega]; simp
      rw [this, zx V 0 (by omega)]; simp [z]
  let f : SConfigG G S → ℝ := fun v => β / 2 * sActionG G v
  have inner : ∀ v v' : SConfigG G S, ∫ w, fac β v v' w ∂(tHaarG G (S := S)) = Real.exp (f v' - f v) * kernel β v v' := fun v v' => by
    unfold fac kernel
    rw [integral_const_mul, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; simp only [f]; ring
  have e3 : ∀ V, ∏ t, ∫ w, fac β (x V t) (x V (t + 1)) (if (t - s).val < D then w else sliceW U t) ∂(tHaarG G (S := S)) =
      outer β s D U * pk β s M (sliceV U s) (sliceV U (s + (D : ZMod n))) V := fun V => by
    rw [prod_from s, ← Finset.prod_range_mul_prod_Ico _ (show D ≤ n by omega)]
    have p1 : ∏ j ∈ Finset.range D, ∫ w, fac β (x V (s + (j : ZMod n))) (x V (s + (j : ZMod n) + 1)) (if (s + (j : ZMod n) - s).val < D then w else sliceW U (s + (j : ZMod n))) ∂(tHaarG G (S := S)) =
        ∏ j ∈ Finset.range D, (Real.exp (f (z s D (sliceV U s) (sliceV U (s + (D : ZMod n))) V (j + 1)) - f (z s D (sliceV U s) (sliceV U (s + (D : ZMod n))) V j)) *
          kernel β (z s D (sliceV U s) (sliceV U (s + (D : ZMod n))) V j) (z s D (sliceV U s) (sliceV U (s + (D : ZMod n))) V (j + 1))) :=
      Finset.prod_congr rfl fun j hj => by
        have hj' := Finset.mem_range.1 hj
        rw [val_from s (by omega)]
        simp only [if_pos hj']
        rw [inner, show s + (j : ZMod n) + 1 = s + ((j + 1 : ℕ) : ZMod n) by push_cast; ring, zx V j (by omega), zx V (j + 1) (by omega)]
    have p2 : ∏ j ∈ Finset.Ico D n, ∫ w, fac β (x V (s + (j : ZMod n))) (x V (s + (j : ZMod n) + 1)) (if (s + (j : ZMod n) - s).val < D then w else sliceW U (s + (j : ZMod n))) ∂(tHaarG G (S := S)) =
        ∏ j ∈ Finset.Ico D n, fac β (sliceV U (s + (j : ZMod n))) (sliceV U (s + (j : ZMod n) + 1)) (sliceW U (s + (j : ZMod n))) :=
      Finset.prod_congr rfl fun j hj => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
        rw [val_from s h2]
        simp only [if_neg (not_lt.2 h1)]
        rw [xo V j h1 h2, xo' V j h1 h2]; simp
    rw [p1, p2, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_range_sub fun j => f (z s D (sliceV U s) (sliceV U (s + (D : ZMod n))) V j)]
    have z0 : z s D (sliceV U s) (sliceV U (s + (D : ZMod n))) V 0 = sliceV U s := by simp [z]
    have zD : z s D (sliceV U s) (sliceV U (s + (D : ZMod n))) V D = sliceV U (s + (D : ZMod n)) := by simp [z, hD]
    rw [z0, zD]
    unfold outer pk
    rw [← Real.exp_add, show f (sliceV U (s + (D : ZMod n))) - f (sliceV U s) = -(β / 2) * sActionG G (sliceV U s) + β / 2 * sActionG G (sliceV U (s + (D : ZMod n))) by simp only [f]; ring]
    ring
  rw [e1]
  simp_rw [e2, e3]
  rw [integral_const_mul, path hβ s M (by omega)]

end YMGap.Between
end
#print axioms YMGap.Between.window

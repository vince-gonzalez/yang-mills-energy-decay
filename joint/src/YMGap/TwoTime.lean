import YangMillsMassGap.R5_Wilson

/-! # Two times on a lattice of any shape

The expectation of a product of two functions of time slices, as a double integral of powers of the transfer kernel. The insertion identity follows
José Cláudio da Silva Junior's proof for cubic lattices. -/

set_option autoImplicit false
open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.TwoTime

variable {d : ℕ} {G : UGroup d}

section Insert
variable {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

lemma weight_le {β : ℝ} (hβ : 0 ≤ β) (z : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S)) : |sliceWeightG G β z| ≤ 1 := by
  unfold sliceWeightG
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (Finset.sum_nonneg fun t _ => add_nonneg (sAction_nonneg _) (tAction_nonneg _ _ _))))

lemma insert_cyclic {β : ℝ} (hβ : 0 ≤ β) (O : (ZMod n → SConfigG G S) → ℝ) (hO : Measurable O) {C : ℝ} (hC : ∀ V, |O V| ≤ C) :
    ∫ U, O (sliceV U) * boltz β U ∂(haarConfigG G (Site := RTorus n S)) =
      ∫ V, O V * ∏ t : ZMod n, kernel β (V t) (V (t + 1)) ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) := by
  have hgm : Measurable fun z : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => O z.1 * sliceWeightG G β z :=
    (hO.comp measurable_fst).mul (continuous_sliceWeight β).measurable
  have hint : Integrable (fun z : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => O z.1 * sliceWeightG G β z)
      ((Measure.pi fun _ : ZMod n => sHaarG G (S := S)).prod (Measure.pi fun _ : ZMod n => tHaarG G (S := S))) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (weight_le hβ z)).trans (hC z.1)
  have h := integral_map (μ := haarConfigG G (Site := RTorus n S)) measurable_slices.aemeasurable hgm.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  have hinner : ∀ V : ZMod n → SConfigG G S, ∫ W, O V * sliceWeightG G β (V, W) ∂(Measure.pi fun _ : ZMod n => tHaarG G (S := S)) =
      O V * ∏ t, kernel β (V t) (V (t + 1)) := fun V => by rw [integral_const_mul, integral_sliceWeight]
  calc ∫ U, O (sliceV U) * boltz β U ∂(haarConfigG G (Site := RTorus n S))
      = ∫ U, O (slicesG G U).1 * sliceWeightG G β (slicesG G U) ∂(haarConfigG G (Site := RTorus n S)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by
          show O (sliceV U) * boltz β U = O (slicesG G U).1 * sliceWeightG G β (slicesG G U)
          rw [boltz_eq_sliceWeight]; rfl)
    _ = _ := h.symm
    _ = _ := integral_prod _ hint
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hinner)

lemma ym_slices {β : ℝ} (hβ : 0 ≤ β) (O : (ZMod n → SConfigG G S) → ℝ) (hO : Measurable O) {C : ℝ} (hC : ∀ V, |O V| ≤ C) :
    ∫ U, O (sliceV U) ∂(ymMeasureG G (Site := RTorus n S) β) = (partitionG G (Site := RTorus n S) β)⁻¹ *
      ∫ V, O V * ∏ t : ZMod n, kernel β (V t) (V (t + 1)) ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) := by
  have hw : Measurable fun U : GaugeConfig G (RTorus n S) => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  rw [ymMeasureG, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hw (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← insert_cyclic hβ O hO hC, ENNReal.toReal_inv, ENNReal.toReal_ofReal (partition_pos (Site := RTorus n S) hβ).le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show (ENNReal.ofReal (boltz β U)).toReal • O (sliceV U) = O (sliceV U) * boltz β U
  rw [ENNReal.toReal_ofReal (show 0 ≤ boltz β U from (Real.exp_pos _).le), smul_eq_mul, mul_comm]

end Insert

variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- The kernel `a(x) K^{(n)}(x, y) b(y)`. -/
def mid (β : ℝ) (n : ℕ) (a b : SConfigG G S → ℝ) (p : SConfigG G S × SConfigG G S) : ℝ := a p.1 * kpowG G β n p * b p.2

lemma mid_meas (β : ℝ) (n : ℕ) {a b : SConfigG G S → ℝ} (ha : Measurable a) (hb : Measurable b) : Measurable (mid β n a b) :=
  ((ha.comp measurable_fst).mul (measurable_kpow β n)).mul (hb.comp measurable_snd)

lemma mid_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) {a b : SConfigG G S → ℝ} {A B : ℝ} (hA : ∀ x, |a x| ≤ A) (hB : ∀ x, |b x| ≤ B) (p : SConfigG G S × SConfigG G S) :
    |mid β n a b p| ≤ A * B := by
  have A0 := (abs_nonneg _).trans (hA p.1)
  unfold mid
  rw [abs_mul, abs_mul]
  refine mul_le_mul ?_ (hB _) (abs_nonneg _) A0
  exact (mul_le_mul (hA _) (abs_kpow_le hβ n p) (abs_nonneg _) A0).trans_eq (mul_one A)

lemma swap {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {u c : X → ℝ} {v : X × X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hc : Measurable c) (u1 : ∀ x, |u x| ≤ 1) (v1 : ∀ p, |v p| ≤ 1) {B : ℝ} (c1 : ∀ x, |c x| ≤ B) :
    ∫ x, ∫ z, u x * (v (x, z) * c z) ∂μ ∂μ = ∫ z, ∫ x, u x * (v (x, z) * c z) ∂μ ∂μ := by
  refine integral_integral_swap (f := fun x z => u x * (v (x, z) * c z)) ?_
  have m : Measurable fun q : X × X => u q.1 * (v q * c q.2) := (hu.comp measurable_fst).mul (hv.mul (hc.comp measurable_snd))
  refine Integrable.of_bound m.aestronglyMeasurable B (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs]
  change |u q.1 * (v q * c q.2)| ≤ B
  rw [abs_mul, abs_mul]
  calc |u q.1| * (|v q| * |c q.2|) ≤ 1 * (1 * B) := by gcongr; exacts [u1 _, v1 _, c1 _]
    _ = B := by ring

/-- One weight at place `n` in a path. -/
def spot (b : SConfigG G S → ℝ) (m n : ℕ) : Fin m → SConfigG G S → ℝ := fun i => if i.val = n then b else fun _ => 1

lemma spot_tail (b : SConfigG G S → ℝ) (m n : ℕ) : Fin.tail (spot b (m + 1) (n + 1)) = spot b m n := by
  funext i; simp [Fin.tail, spot]

lemma spot_tail0 (b : SConfigG G S → ℝ) (m : ℕ) : Fin.tail (spot b (m + 1) 0) = fun _ _ => 1 := by
  funext i; simp [Fin.tail, spot]

lemma row_meas (β : ℝ) (x : SConfigG G S) : Measurable fun c : SConfigG G S => kernel β x c := by
  have h := (measurable_kernel (G := G) (S := S) β).comp (measurable_prodMk_left : Measurable (Prod.mk x : SConfigG G S → SConfigG G S × SConfigG G S))
  exact h

lemma col_meas (β : ℝ) (r : ℕ) (y : SConfigG G S) : Measurable fun z : SConfigG G S => kpowG G β r (z, y) := by
  have h := (measurable_kpow (G := G) (S := S) β r).comp (measurable_prodMk_right : Measurable fun z : SConfigG G S => (z, y))
  exact h

/-- **One insertion splits the path.** -/
lemma wk_spot {β : ℝ} (hβ : 0 ≤ β) {b : SConfigG G S → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x, |b x| ≤ B) (r : ℕ) : ∀ (n : ℕ) (x y : SConfigG G S),
    wk β (n + 1 + r) (spot b (n + 1 + r) n) x y = ∫ z, kpowG G β n (x, z) * b z * kpowG G β r (z, y) ∂(sHaarG G (S := S))
  | 0, x, y => by
    have e : ∀ m, m = r + 1 → wk β m (spot b m 0) x y = ∫ z, kpowG G β 0 (x, z) * b z * kpowG G β r (z, y) ∂(sHaarG G (S := S)) := by
      rintro _ rfl
      show ∫ c, kernel β x c * spot b (r + 1) 0 0 c * wk β r (Fin.tail (spot b (r + 1) 0)) c y ∂(sHaarG G (S := S)) = _
      refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
      simp only
      rw [spot_tail0, wk_one]; rfl
    exact e _ (by omega)
  | n + 1, x, y => by
    have e : ∀ m, m = (n + 1 + r) + 1 → wk β m (spot b m (n + 1)) x y = ∫ z, kpowG G β (n + 1) (x, z) * b z * kpowG G β r (z, y) ∂(sHaarG G (S := S)) := by
      rintro _ rfl
      show ∫ c, kernel β x c * spot b (n + 1 + r + 1) (n + 1) 0 c * wk β (n + 1 + r) (Fin.tail (spot b (n + 1 + r + 1) (n + 1))) c y ∂(sHaarG G (S := S)) = _
      have h1 : ∀ c, kernel β x c * spot b (n + 1 + r + 1) (n + 1) 0 c * wk β (n + 1 + r) (Fin.tail (spot b (n + 1 + r + 1) (n + 1))) c y =
          ∫ z, kernel β x c * (kpowG G β n (c, z) * (b z * kpowG G β r (z, y))) ∂(sHaarG G (S := S)) := fun c => by
        rw [spot_tail, wk_spot hβ hb hB r n c y, integral_const_mul]
        simp [spot, mul_assoc]
      have h2 : ∀ z, kpowG G β (n + 1) (x, z) * b z * kpowG G β r (z, y) =
          ∫ c, kernel β x c * (kpowG G β n (c, z) * (b z * kpowG G β r (z, y))) ∂(sHaarG G (S := S)) := fun z => by
        show (∫ c, kernel β x c * kpowG G β n (c, z) ∂(sHaarG G (S := S))) * b z * kpowG G β r (z, y) = _
        rw [mul_assoc, ← integral_mul_const]
        exact integral_congr_ae (Filter.Eventually.of_forall fun c => by ring)
      simp_rw [h1, h2]
      exact swap (sHaarG G (S := S)) (u := fun c => kernel β x c) (v := kpowG G β n) (c := fun z => b z * kpowG G β r (z, y))
        (row_meas β x) (measurable_kpow β n) (hb.mul (col_meas β r y)) (fun c => abs_kernel_le hβ x c) (abs_kpow_le hβ n)
        (fun z => by
          rw [abs_mul]
          exact (mul_le_mul (hB z) (abs_kpow_le hβ r (z, y)) (abs_nonneg _) ((abs_nonneg _).trans (hB z))).trans_eq (mul_one B))
    exact e _ (by omega)

lemma kpow_symm {β : ℝ} (hβ : 0 ≤ β) : ∀ (n : ℕ) (x y : SConfigG G S), kpowG G β n (x, y) = kpowG G β n (y, x) := by
  have flip : ∀ (n : ℕ) (x y : SConfigG G S), kpowG G β (n + 1) (x, y) = ∫ z, kpowG G β n (x, z) * kernel β z y ∂(sHaarG G (S := S)) := fun n x y => by
    have h := wk_spot (S := S) hβ (b := fun _ => (1 : ℝ)) measurable_const (B := 1) (fun _ => by simp) 0 n x y
    have e : spot (fun _ : SConfigG G S => (1 : ℝ)) (n + 1 + 0) n = fun _ _ => 1 := by funext i; simp [spot]
    rw [e, wk_one] at h
    refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
    simp only [mul_one]; rfl
  intro n
  induction n with
  | zero => exact fun x y => kernel_symm β x y
  | succ n ih =>
    intro x y
    rw [flip]
    show _ = ∫ z, kernel β y z * kpowG G β n (z, x) ∂(sHaarG G (S := S))
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [ih x z, kernel_symm β z y, mul_comm]

/-- **Two times.** On the lattice with `n + 1 + r + 1` time steps, the expectation of `a` at time `0` times `b` at time `n + 1`. -/
theorem two_time {β : ℝ} (hβ : 0 ≤ β) {a b : SConfigG G S → ℝ} (ha : Measurable a) (hb : Measurable b) {A B : ℝ} (hA : ∀ x, |a x| ≤ A) (hB : ∀ x, |b x| ≤ B)
    (n r : ℕ) : ∫ U, a (sliceV U 0) * b (sliceV U ((n + 1 : ℕ) : ZMod (n + 1 + r + 1))) ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) S) β) =
      (partitionG G (Site := RTorus (n + 1 + r + 1) S) β)⁻¹ * ∫ x, ∫ y, mid β n a b (x, y) * kpowG G β r (x, y) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := by
  have A0 : ∀ x : SConfigG G S, 0 ≤ A := fun x => (abs_nonneg _).trans (hA x)
  have B0 : ∀ x : SConfigG G S, 0 ≤ B := fun x => (abs_nonneg _).trans (hB x)
  have x0 : SConfigG G S := fun _ => 1
  have hO : Measurable fun V : ZMod (n + 1 + r + 1) → SConfigG G S => a (V 0) * b (V ((n + 1 : ℕ) : ZMod (n + 1 + r + 1))) :=
    (ha.comp (show Measurable fun V : ZMod (n + 1 + r + 1) → SConfigG G S => V 0 from measurable_pi_apply 0)).mul
      (hb.comp (show Measurable fun V : ZMod (n + 1 + r + 1) → SConfigG G S => V ((n + 1 : ℕ) : ZMod (n + 1 + r + 1)) from measurable_pi_apply _))
  rw [ym_slices hβ (fun V => a (V 0) * b (V ((n + 1 : ℕ) : ZMod (n + 1 + r + 1)))) hO (C := A * B) fun V => by
    rw [abs_mul]; exact mul_le_mul (hA _) (hB _) (abs_nonneg _) (A0 x0)]
  congr 1
  let F : Fin (n + 1 + r + 1) → SConfigG G S → ℝ := Fin.cons a (spot b (n + 1 + r) n)
  have hF : ∀ t, Measurable (F t) := fun t => by
    induction t using Fin.cases with
    | zero => exact ha
    | succ i =>
      show Measurable (spot b (n + 1 + r) n i)
      unfold spot; split_ifs
      · exact hb
      · exact measurable_const
  have hFC : ∀ t x, |F t x| ≤ max (max A B) 1 := fun t x => by
    induction t using Fin.cases with
    | zero => exact (hA x).trans ((le_max_left _ _).trans (le_max_left _ _))
    | succ i =>
      show |spot b (n + 1 + r) n i x| ≤ _
      unfold spot; split_ifs
      · exact (hB x).trans ((le_max_right _ _).trans (le_max_left _ _))
      · simp
  have cast : ((n + 1 : ℕ) : ZMod (n + 1 + r + 1)) = (⟨n + 1, by omega⟩ : Fin (n + 1 + r + 1)) :=
    ZMod.val_injective (n + 1 + r + 1) (by rw [ZMod.val_natCast_of_lt (by omega)]; rfl)
  rw [cast]
  have pr : ∀ V : Fin (n + 1 + r + 1) → SConfigG G S, ∏ t, F t (V t) = a (V 0) * b (V (⟨n + 1, by omega⟩ : Fin (n + 1 + r + 1))) := fun V => by
    rw [Fin.prod_univ_succ]
    congr 1
    have hi : n < n + 1 + r := by omega
    rw [Finset.prod_eq_single (⟨n, hi⟩ : Fin (n + 1 + r))]
    · show spot b (n + 1 + r) n ⟨n, hi⟩ (V (Fin.succ ⟨n, hi⟩)) = _
      simp [spot]
    · intro i _ hne
      show spot b (n + 1 + r) n i _ = 1
      have : i.val ≠ n := fun h => hne (Fin.ext h)
      simp [spot, this]
    · simp
  have h := integral_cyclic_fin (G := G) (S := S) hβ (n + 1 + r) F hF (le_max_of_le_right zero_le_one) hFC
  simp_rw [Finset.prod_mul_distrib, pr] at h
  refine h.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show a x * wk β (n + 1 + r) (Fin.tail F) x x = ∫ y, mid β n a b (x, y) * kpowG G β r (x, y) ∂(sHaarG G (S := S))
  rw [show Fin.tail F = spot b (n + 1 + r) n from Fin.tail_cons _ _, wk_spot hβ hb hB, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show a x * (kpowG G β n (x, y) * b y * kpowG G β r (y, x)) = a x * kpowG G β n (x, y) * b y * kpowG G β r (x, y)
  rw [kpow_symm hβ r y x]; ring

end YMGap.TwoTime
end
#print axioms YMGap.TwoTime.two_time

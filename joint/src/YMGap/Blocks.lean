import YMGap.Clay
import YMGap.BoxWilson

/-! # A second finite-box route to the Clay target

The box inequality of `Clay` compares partition functions. Here the input is an inequality for one Wilson measure: the variance of a function of
a big block is at most `K` times the sum of its local variances over blocks of bounded physical size, and the insertion, seen from outside its own
block, is bounded. Both are asked for at infinitely many times, periods and meshes, with constants that do not depend on them. Neither is proved here. -/

open OpenAI YangMills YangMills.Wilson
open MeasureTheory Set Filter Function YMGap.BoxAvg YMGap.BoxWilson
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Blocks

section Shift
variable {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)

/-- The step of one unit of time on the lattice. -/
def unit : Site (C.period p * C.denominator N) :=
  Pi.single timeAxis (((C.denominator N).val : ℕ) : ZMod (C.period p * C.denominator N).val)

lemma unit_time (y : Site (C.period p * C.denominator N)) :
    (y + unit C N p) timeAxis = y timeAxis + (((C.denominator N).val : ℤ) : ZMod (C.period p * C.denominator N).val) := by
  change y timeAxis + (Pi.single timeAxis _ : Site (C.period p * C.denominator N)) timeAxis = _
  rw [Pi.single_eq_same, Int.cast_natCast]

lemma unit_ne (y : Site (C.period p * C.denominator N)) {i : Axis} (hi : i ≠ timeAxis) : (y + unit C N p) i = y i := by
  change y i + (Pi.single timeAxis _ : Site (C.period p * C.denominator N)) i = _
  rw [Pi.single_eq_of_ne hi, add_zero]

end Shift

section Mean
variable {g : GaugeGroup} {l : ℕ+}

/-- Translation of the links. -/
def move (b : Site l) (U : Configuration g l) : Configuration g l := fun e => U (e.1 + b, e.2)

lemma energy_move (b : Site l) (U : Configuration g l) : wilsonEnergy (move b U) = wilsonEnergy U := by
  unfold wilsonEnergy
  refine Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl _)) _ _ fun p => ?_
  have e : plaquette (move b U) p.1 p.2.val.1 p.2.val.2 = plaquette U (p.1 + b) p.2.val.1 p.2.val.2 := by
    simp only [plaquette, move, add_right_comm]
  rw [e]; rfl

lemma pi_move (haar : Measure g.image) [IsProbabilityMeasure haar] (b : Site l) :
    MeasurePreserving (move (g := g) b) (Measure.pi fun _ => haar) (Measure.pi fun _ => haar) := by
  let s : (Site l × Axis) ≃ (Site l × Axis) := (Equiv.addRight b).prodCongr (Equiv.refl _)
  have h := (measurePreserving_piCongrLeft (fun _ : Site l × Axis => haar) s).symm
  exact h

/-- The Wilson measure does not change under translations. -/
lemma law_move (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (b : Site l) (F : C(Configuration g l, ℂ)) :
    ∫ U, F (move b U) ∂(wilsonLaw g l β haar) = ∫ U, F U ∂(wilsonLaw g l β haar) := by
  have hc : Continuous (move (g := g) b) := by unfold move; fun_prop
  have h1 := law_int haar β (F.comp ⟨move b, hc⟩)
  have h2 := law_int haar β F
  rw [show (∫ U, F (move b U) ∂(wilsonLaw g l β haar)) = ∫ U, (F.comp ⟨move b, hc⟩) U ∂(wilsonLaw g l β haar) from rfl, h1, h2]
  have hm : AEStronglyMeasurable (fun U : Configuration g l => F U * ((Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β : ℝ) : ℂ))
      (Measure.map (move (g := g) b) (Measure.pi fun _ => haar)) :=
    (F.continuous.mul (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _))).aestronglyMeasurable
  have h3 := integral_map hc.aemeasurable hm
  rw [(pi_move haar b).map_eq] at h3
  rw [h3]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [energy_move]; rfl

lemma mean_shift (C : WilsonFamily g) (hc : ∀ N p v x, Continuous (C.insertion N p v x))
    (ht : ∀ N p v (x b : Site (C.period p * C.denominator N)) U, C.insertion N p v (x + b) U = C.insertion N p v x (fun e => U (e.1 + b, e.2)))
    (N p : ℕ) (v : C.Token) (x b : Site (C.period p * C.denominator N)) :
    ∫ U, C.insertion N p v (x + b) U ∂(wilsonLaw g _ (C.beta N p) C.haar) = ∫ U, C.insertion N p v x U ∂(wilsonLaw g _ (C.beta N p) C.haar) := by
  have := C.probability
  exact (integral_congr_ae (Eventually.of_forall fun U => ht N p v x b U)).trans (law_move C.haar (C.beta N p) b ⟨_, hc N p v x⟩)

end Mean

/-- **The block inequality**, for one token and one sequence of periods. -/
def BlockBounds {g : GaugeGroup} (C : WilsonFamily g) (v : C.Token) (order : ℕ → ℕ) : Prop :=
  ∃ (R : ℕ) (K : ℝ), 0 < K ∧ ∃ᶠ n : ℕ in atTop, ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    (∀ w' (F : C(Configuration g (C.period (order k) * C.denominator N), ℂ)) (F' : (Axis → ZMod (C.period (order k)).val) → C(Configuration g (C.period (order k) * C.denominator N), ℂ)),
      Dep (box _ (C.period (order k)) (C.denominator N) n w') F → (∀ w, Dep (box _ (C.period (order k)) (C.denominator N) R w)ᶜ (F' w)) →
      ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar) ≤
      K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)) ∧
    ∀ w x, inb _ (C.period (order k)) (C.denominator N) 1 w x → ∀ F : C(Configuration g (C.period (order k) * C.denominator N), ℂ),
      Dep (box _ (C.period (order k)) (C.denominator N) R w)ᶜ F →
      ‖∫ U, C.insertion N (order k) v x U * F U ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ^ 2 ≤
        K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)

lemma g1 {l : ℕ} (n D : ℕ) (j : ℤ) : (((n : ℤ) * D + j : ℤ) : ZMod l) + ((D : ℤ) : ZMod l) = ((((n + 1 : ℕ) : ℤ) * D + j : ℤ) : ZMod l) := by
  push_cast; ring

lemma g2 {l D : ℕ} (P : ℕ) (j : ℤ) : (j : ZMod l) = (((0 : ZMod P).val * D : ℕ) : ZMod l) + (j : ZMod l) := by simp

lemma g3 {l : ℕ} (m D : ℕ) (j : ℤ) : (((m : ℤ) * D + j : ℤ) : ZMod l) = ((m * D : ℕ) : ZMod l) + (j : ZMod l) := by push_cast; ring

lemma g4 {l : ℕ} (a b : ℤ) : (a : ZMod l) - (b : ZMod l) = ((a - b : ℤ) : ZMod l) := by push_cast; ring

/-- An insertion only sees links near its site, once one unit is longer than its stencil. -/
lemma ins_dep {g : GaugeGroup} {C : WilsonFamily g} (hr : WilsonRegularity C) (v : C.Token) :
    ∃ s : ℕ, ∀ N p (x : Site (C.period p * C.denominator N)), s ≤ (C.denominator N).val →
      Dep {e | ∀ a, near ((C.denominator N).val : ℤ) (e.1 a - x a)} (C.insertion N p v x) := by
  obtain ⟨S, hS⟩ := hr.localSupport v
  refine ⟨S.sup fun z => Finset.univ.sup fun a => (z a).natAbs, fun N p x hs U V h => hS N p x U V fun e he _ => h e fun a => ?_⟩
  obtain ⟨z, hz, e1⟩ := Finset.mem_image.1 he
  refine ⟨z a, ?_, ?_⟩
  · have h0 : (z a).natAbs ≤ Finset.univ.sup fun a => (z a).natAbs := Finset.le_sup (f := fun a => (z a).natAbs) (Finset.mem_univ a)
    have h1 := Finset.le_sup (f := fun z : Axis → ℤ => Finset.univ.sup fun a => (z a).natAbs) hz
    have h2 := (h0.trans h1).trans hs
    zify at h2
    exact h2
  · rw [← e1]
    exact add_sub_cancel_right _ _

/-- The place of a site as an integer. -/
lemma int_place {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) (y : Site (C.period p * C.denominator N)) (a : Axis) (m : ℤ)
    (h : |C.place N p y a - m| < 1) : ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧
      y a = ((m * (C.denominator N).val + j : ℤ) : ZMod (C.period p * C.denominator N).val) := by
  have hD : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  refine ⟨(y a).valMinAbs - m * (C.denominator N).val, ?_, by rw [add_sub_cancel, ZMod.coe_valMinAbs]⟩
  change |((C.denominator N).val : ℝ)⁻¹ * ((y a).valMinAbs : ℝ) - m| < 1 at h
  have e : ((C.denominator N).val : ℝ)⁻¹ * ((y a).valMinAbs : ℝ) - m = (((y a).valMinAbs : ℝ) - m * (C.denominator N).val) / (C.denominator N).val := by
    field_simp
  rw [e, abs_div, abs_of_pos hD, div_lt_one hD] at h
  have : |(((y a).valMinAbs - m * (C.denominator N).val : ℤ) : ℝ)| ≤ (((C.denominator N).val : ℤ) : ℝ) := by
    push_cast; exact h.le
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- **Steps at single sites from an inequality about boxes.** -/
theorem sparse_of_blocks {g : GaugeGroup} (C : WilsonFamily g) (hr : WilsonRegularity C)
    (ht : ∀ N p v (x b : Site (C.period p * C.denominator N)) U, C.insertion N p v (x + b) U = C.insertion N p v x (fun e => U (e.1 + b, e.2)))
    {order : ℕ → ℕ} (ho : StrictMono order) (w : C.Token) (h : BlockBounds C w order) : Lat.SparseDecay C w order := by
  let v : Fin 2 → C.Token := fun _ => w
  obtain ⟨R, K, hK, h⟩ := h
  let κ : ℝ := 1
  have hκ : 0 < κ := one_pos
  have := C.probability
  obtain ⟨s0, hs0⟩ := ins_dep hr (v 0)
  obtain ⟨s1, hs1⟩ := ins_dep hr (v 1)
  let G : ℕ := (4 * R + 7) ^ 4
  let Q : ℕ := (G + 1) * (2 * R + 1)
  have hQ : 0 < Q := by positivity
  let θ : ℝ := K * (G : ℝ) ^ 2 / (1 + K * (G : ℝ) ^ 2)
  have hG : (0 : ℝ) < G := by simp only [G]; positivity
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := by rw [div_lt_one (by positivity)]; linarith
  let L : ℝ := -Real.log θ
  have hL : 0 < L := neg_pos.2 (Real.log_neg θ0 θ1)
  have hθ : ∀ j : ℕ, θ ^ j = Real.exp (-(L * j)) := fun j => by
    rw [show -(L * j) = j * Real.log θ by simp only [L]; ring, Real.exp_nat_mul, Real.exp_log θ0]
  let c : ℕ := 2 * R + 6
  let a : ℝ := L / (2 * Q)
  have ha : 0 < a := by positivity
  let K' : ℝ := K * Real.exp (L * (c / (2 * Q) + 1))
  let b : ℝ := min κ a
  have hb : 0 < b := lt_min hκ ha
  have hlim : Tendsto (fun n : ℕ => (2 * K' + 1) * Real.exp (-(b / 2 * n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => b / 2 * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * K' + 1)
    simpa [Function.comp_def] using this
  refine ⟨b / 2, half_pos hb, (h.and_eventually ((eventually_ge_atTop c).and (hlim.eventually (gt_mem_nhds one_pos)))).mono
    fun n ⟨h, hn, hsm⟩ => ?_⟩
  have eP : ∀ᶠ k : ℕ in atTop, 2 * (n + R + 5) ≤ (C.period (order k)).val :=
    (C.periodStrict.tendsto_atTop.comp ho.tendsto_atTop).eventually_ge_atTop _
  have eD : ∀ᶠ N : ℕ in atTop, s0 ≤ (C.denominator N).val ∧ s1 ≤ (C.denominator N).val :=
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop _).and (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop _)
  refine (h.and_eventually eP).mono fun k ⟨h, hP⟩ => (h.and_eventually eD).mono fun N ⟨⟨h1, h2'⟩, d0, d1⟩ => ?_
  have h2 := fun _ : Fin 2 => h2'
  let x : Site (C.period (order k) * C.denominator N) := 0
  let y : Site (C.period (order k) * C.denominator N) := Lat.timeSite C N (order k) n
  have hy' : y + unit C N (order k) = Lat.timeSite C N (order k) (n + 1) := by
    simp only [y, unit, Lat.timeSite]
    rw [show (timeAxis : Axis) = 3 from rfl, ← Pi.single_add]
    rw [show (n + 1) * (C.denominator N).val = n * (C.denominator N).val + (C.denominator N).val by ring, Nat.cast_add]
  have hx1 : ‖C.place N (order k) x‖ < 1 := by simp only [x]; rw [Lat.place_zero, norm_zero]; exact one_pos
  have hy1 : ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < 1 := by
    simp only [y]
    rw [Lat.place_time N (order k) n (by omega), show (timeAxis : Axis) = 3 from rfl, sub_self, norm_zero]; exact one_pos
  have ev : (![w, w] : Fin 2 → C.Token) = v := by ext i; fin_cases i <;> rfl
  unfold Lat.latticeTwo
  rw [ev, ← hy']
  change ‖C.finiteMoment N (order k) v ![x, y] - C.finiteMoment N (order k) v ![x, y + unit C N (order k)]‖ ≤ _
  set μ := wilsonLaw g (C.period (order k) * C.denominator N) (C.beta N (order k)) C.haar with hμ
  let I : Fin 2 → Site (C.period (order k) * C.denominator N) → C(Configuration g (C.period (order k) * C.denominator N), ℂ) :=
    fun i x => ⟨C.insertion N (order k) (v i) x, hr.continuous N (order k) (v i) x⟩
  have mom : ∀ y, C.finiteMoment N (order k) v ![x, y] = ∫ U, I 0 x U * I 1 y U ∂μ := fun y => by
    unfold WilsonFamily.finiteMoment
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [Fin.prod_univ_two]
    rfl
  have px : ∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧ x i = (j : ZMod (C.period (order k) * C.denominator N).val) := fun i => by
    obtain ⟨j, hj, e⟩ := int_place C N (order k) x i 0 (by
      have := (PiLp.norm_apply_le (C.place N (order k) x) i).trans_lt hx1
      simpa using this)
    exact ⟨j, hj, by rw [e]; simp⟩
  have py : ∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧
      y i = (((if i = timeAxis then (n : ℤ) else 0) * (C.denominator N).val + j : ℤ) : ZMod (C.period (order k) * C.denominator N).val) := fun i =>
    int_place C N (order k) y i _ (by
      have := (PiLp.norm_apply_le (C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)) i).trans_lt hy1
      rw [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs] at this
      by_cases hi : i = timeAxis
      · simpa [hi] using this
      · simpa [hi] using this)
  have py' : ∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧
      (y + unit C N (order k)) i = (((if i = timeAxis then ((n + 1 : ℕ) : ℤ) else 0) * (C.denominator N).val + j : ℤ) : ZMod (C.period (order k) * C.denominator N).val) := fun i => by
    obtain ⟨j, hj, e⟩ := py i
    refine ⟨j, hj, ?_⟩
    by_cases hi : i = timeAxis
    · subst hi
      rw [unit_time, e, if_pos rfl, if_pos rfl]; exact g1 _ _ _
    · rw [unit_ne _ _ _ _ hi, e, if_neg hi, if_neg hi]
  let j : ℕ := (n - c) / (2 * Q)
  have hj : 2 * j * Q + c ≤ n := by
    have := Nat.div_mul_le_self (n - c) (2 * Q)
    have e : 2 * j * Q = (n - c) / (2 * Q) * (2 * Q) := by simp only [j]; ring
    omega
  have hj2 : (n : ℝ) ≤ (j + 1) * (2 * Q) + c := by
    have := Nat.lt_div_mul_add (a := n - c) (b := 2 * Q) (by omega)
    have e : n ≤ (j + 1) * (2 * Q) + c := by
      have : (j + 1) * (2 * Q) = (n - c) / (2 * Q) * (2 * Q) + 2 * Q := by simp only [j]; ring
      omega
    exact_mod_cast e
  have est : ∀ m : ℕ, (m = n ∨ m = n + 1) → ∀ y : Site (C.period (order k) * C.denominator N),
      (∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧ y i = (((if i = timeAxis then (m : ℤ) else 0) * (C.denominator N).val + j : ℤ) : ZMod (C.period (order k) * C.denominator N).val)) →
      ‖∫ U, I 0 x U * I 1 y U ∂μ - (∫ U, I 0 x U ∂μ) * ∫ U, I 1 y U ∂μ‖ ≤ K' * Real.exp (-(b * n)) := fun m hm y hy => by
    have : NeZero (C.period (order k)).val := ⟨(C.period (order k)).pos.ne'⟩
    have mP : m < (C.period (order k)).val := by omega
    have i0 : inb (C.period (order k) * C.denominator N) (C.period (order k)) (C.denominator N) 1 0 x := fun i => by
      obtain ⟨j, hj, e⟩ := px i
      exact ⟨j, by simpa using hj, by rw [e]; exact g2 _ _⟩
    have i1 : inb (C.period (order k) * C.denominator N) (C.period (order k)) (C.denominator N) 1 (fun i => if i = timeAxis then (m : ZMod (C.period (order k)).val) else 0) y := fun i => by
      obtain ⟨j, hj, e⟩ := hy i
      refine ⟨j, by simpa using hj, ?_⟩
      rw [e]
      by_cases hi : i = timeAxis
      · simp only [hi, if_true]
        rw [ZMod.val_natCast_of_lt mP]; exact g3 _ _ _
      · simp only [hi, if_false, zero_mul, zero_add]; exact g2 _ _
    obtain ⟨jx, hjx, ex⟩ := px timeAxis
    obtain ⟨jy, hjy, ey⟩ := hy timeAxis
    rw [if_pos rfl] at ey
    have q1 := abs_le.1 hjx
    have q2 := abs_le.1 hjy
    have hD : (1 : ℤ) ≤ (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
    have hm' : (n : ℤ) ≤ m ∧ (m : ℤ) ≤ n + 1 := by omega
    have r1 := mul_le_mul_of_nonneg_right hm'.1 (by omega : (0 : ℤ) ≤ (C.denominator N).val)
    have r2 := mul_le_mul_of_nonneg_right hm'.2 (by omega : (0 : ℤ) ≤ (C.denominator N).val)
    have main := cov (haar := C.haar) (β := C.beta N (order k)) (PNat.mul_coe _ _) R n (2 * j) hK.le (h1 _) i0 i1 (A := I 0 x) (A' := I 1 y)
      (h2 0 _ x i0) (h2 1 _ y i1) ((hs0 N (order k) x d0).mono fun e he => he timeAxis) (hs1 N (order k) y d1)
      (c := m * (C.denominator N).val + jy - jx) (by rw [ey, ex]; exact g4 _ _) (by nlinarith) (by nlinarith) hj hP
    have e2 : K ^ 2 * (K * ((4 * R + 7) ^ 4 : ℕ) ^ 2 / (1 + K * ((4 * R + 7) ^ 4 : ℕ) ^ 2)) ^ (2 * j) = (K * θ ^ j) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm j 2]
    rw [e2] at main
    have m2 := le_of_sq_le_sq main (by positivity)
    refine m2.trans ?_
    rw [hθ, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le
    have b1 : b * n ≤ a * n := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    have b2 : a * n ≤ L * (j + 1 + c / (2 * Q)) := by
      have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
      have : a * n ≤ a * ((j + 1) * (2 * Q) + c) := mul_le_mul_of_nonneg_left hj2 ha.le
      refine this.trans_eq ?_
      simp only [a]; field_simp
    linarith
  have e1 := est n (Or.inl rfl) y py
  have e2 := est (n + 1) (Or.inr rfl) _ py'
  have e3 : ‖∫ U, I 0 x U ∂μ‖ * ‖∫ U, I 1 y U ∂μ - ∫ U, I 1 (y + unit C N (order k)) U ∂μ‖ ≤ Real.exp (-(κ * n)) := by
    have : ∫ U, I 1 (y + unit C N (order k)) U ∂μ = ∫ U, I 1 y U ∂μ := mean_shift C hr.continuous ht N (order k) w y (unit C N (order k))
    rw [this, sub_self, norm_zero, mul_zero]; exact (Real.exp_pos _).le
  have e3' : ‖(∫ U, I 0 x U ∂μ) * (∫ U, I 1 y U ∂μ - ∫ U, I 1 (y + unit C N (order k)) U ∂μ)‖ ≤ Real.exp (-(b * n)) := by
    rw [norm_mul]
    exact e3.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))))
  rw [mom, mom]
  set p := ∫ U, I 0 x U * I 1 y U ∂μ
  set p' := ∫ U, I 0 x U * I 1 (y + unit C N (order k)) U ∂μ
  set α := ∫ U, I 0 x U ∂μ
  set γ := ∫ U, I 1 y U ∂μ
  set γ' := ∫ U, I 1 (y + unit C N (order k)) U ∂μ
  have e : p - p' = (p - α * γ) - (p' - α * γ') + α * (γ - γ') := by ring
  rw [e]
  have f1 := norm_add_le ((p - α * γ) - (p' - α * γ')) (α * (γ - γ'))
  have f2 := norm_sub_le (p - α * γ) (p' - α * γ')
  have f3 : Real.exp (-(b * n)) = Real.exp (-(b / 2 * n)) * Real.exp (-(b / 2 * n)) := by rw [← Real.exp_add]; congr 1; ring
  have f4 : (2 * K' + 1) * Real.exp (-(b * n)) ≤ Real.exp (-(b / 2 * n)) := by
    rw [f3, ← mul_assoc]
    have := mul_le_mul_of_nonneg_right hsm.le (Real.exp_pos (-(b / 2 * n))).le
    linarith
  linarith


/-- The block inequality for the energy density along some sequence of periods. -/
def BlockInequality {g : GaugeGroup} (run : Construction g) : Prop :=
  ∃ (p : ℕ → ℕ) (hp : StrictMono p) (v : run.family.Token), (run.refine p hp).hierarchy.project v = energy (run.refine p hp).hierarchy ∧
    BlockBounds run.family v (p ∘ (run.refine p hp).indices)

theorem hasMass_of_blocks {g : GaugeGroup} {B : Maxwell.Reference g} {run : Construction g} (hR : run.Realizes B) (h : BlockInequality run) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p), Clay.HasMass (run.refine p hp).hierarchy := by
  obtain ⟨p, hp, v, hv, hb⟩ := h
  obtain ⟨_, lattice, values, hF, hL⟩ := hR
  have L := hL p hp
  have hm := hp.comp (run.refine p hp).increasing
  obtain ⟨W⟩ := L.ward
  obtain ⟨P⟩ := L.vacuumSectors
  have hs := sparse_of_blocks run.family lattice.regular lattice.translate hm v hb
  obtain ⟨κ, A, hκ, hu⟩ := (Lat.sparse_iff_uniform _ L.reconstruction P hF hm L.pointwise hv).1 hs
  obtain ⟨m, hmm⟩ := hu (run.refine p hp).hierarchy.selected
  exact ⟨p, hp, (Clay.hasMass_iff L).2 ⟨κ, m, A, hκ, hmm⟩⟩

/-- **Existence and the block inequality give the Clay problem.** Neither is proved here. -/
theorem clay_of_blocks (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g),
    run.Realizes B ∧ BlockInequality run) : Clay.YangMillsExistenceAndMassGap := fun g hg => by
  obtain ⟨B, run, hR, hb⟩ := h g hg
  exact ⟨B, run, hR, hasMass_of_blocks hR hb⟩

end YMGap.Blocks
end

#print axioms YMGap.Blocks.mean_shift
#print axioms YMGap.Blocks.clay_of_blocks

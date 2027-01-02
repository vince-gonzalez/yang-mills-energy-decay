import YMGap.Weak
import YMGap.Bump

/-! # The block step with a moving coarse field

At weak coupling the coarse links of a block step move by about `β ^ (-1/2)`. Let `V` be a coarse field of this size. The partition function with `V` in place of 1 tends to the Gaussian number times `exp(-en/2)`, where `en` is the energy of the scaled field (`flat_field`). The energy doubles exactly on a torus of twice the length, so it cancels in the number of the box, and the limit does not depend on `V` (`deep_field`). Fields with `β (1 - Re tr V / 2) ≤ R` on all links form a compact family in the scaled coordinates. So one `β₀` serves all of them (`drift`), with a size `L` that does not depend on `R` (`drift_pass`). -/

set_option autoImplicit false
open MeasureTheory Filter Topology Finset YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
open YangMillsMassGap.G5A.UGroup (su2)
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace YMGap.Deep
open YMGap.Tree YMGap.Form YMGap.Ball YMGap.Frozen YMGap.Layers YMGap.Gauss Chess

variable {X : Type} [Lattice4D X] [Chess X] [Fintype X] [DecidableEq X]

/-- A coarse gauge field. The coarse link at the corner `x` in the direction `μ` is `V x μ`. Values at other sites are not used. -/
abbrev Big (X : Type) := X → Fin 4 → su2.carrier

/-- The price for a coarse field `V`. -/
def pinV (V : Big X) (U : GaugeConfig su2 X) : ℝ := ∑ x, ∑ μ : Fin 4, if corner x then tt (U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, μ⟩ * (V x μ)⁻¹) else 0

/-- The blocked weight of the coarse field `V`, up to a constant for each link. For `V = 1` it is the frozen partition function. -/
def frzV (β γ : ℝ) (V : Big X) : ℝ := ∫ U, Real.exp (-(γ * pinV V U)) * boltz β U ∂(haarConfigG su2 (Site := X))

lemma frzV_one (β γ : ℝ) : frzV β γ (1 : Big X) = frz su2 β γ (corner (X := X)) := by
  unfold frzV frz pinV pin; simp only [Pi.one_apply, inv_one, mul_one]

lemma pinV_cont (V : Big X) : Continuous (pinV V) := by
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => ?_
  split_ifs
  · have c1 : Continuous fun U : GaugeConfig su2 X => U ⟨x, μ⟩ := continuous_apply _
    have c2 : Continuous fun U : GaugeConfig su2 X => U ⟨Lattice4D.shift x μ, μ⟩ := continuous_apply _
    have c3 : Continuous fun U : GaugeConfig su2 X => U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, μ⟩ * (V x μ)⁻¹ := (c1.mul c2).mul continuous_const
    exact (tt_cont (G := su2)).comp c3
  · exact continuous_const

lemma pinV_inv (V : Big X) (g : X → su2.carrier) (U : GaugeConfig su2 X) (hg : ∀ x, corner x → g x = 1) : pinV V (gaugeAction g U) = pinV V U := by
  unfold pinV
  refine sum_congr rfl fun x _ => sum_congr rfl fun μ _ => ?_
  by_cases h : corner x
  · rw [if_pos h, if_pos h]
    have h2 : corner (Lattice4D.shift (Lattice4D.shift x μ) μ) := fun ν => by
      rw [odd_shift, odd_shift]
      split_ifs <;> simp [h ν]
    congr 2
    show g x * U ⟨x, μ⟩ * (g (Lattice4D.shift x μ))⁻¹ * (g (Lattice4D.shift x μ) * U ⟨Lattice4D.shift x μ, μ⟩ * (g (Lattice4D.shift (Lattice4D.shift x μ) μ))⁻¹) = _
    rw [hg x h, hg _ h2]; group
  · rw [if_neg h, if_neg h]

lemma weightV_cont (β γ : ℝ) (V : Big X) : Continuous fun U => Real.exp (-(γ * pinV V U)) * boltz β U :=
  (Real.continuous_exp.comp (continuous_const.mul (pinV_cont V)).neg).mul (Real.continuous_exp.comp (continuous_wilsonAction β).neg)

/-- The gauge of the trees does not touch the coarse field. -/
theorem fixedV (β γ : ℝ) (V : Big X) : frzV β γ V = ∫ U, Real.exp (-(γ * pinV V (put tree U))) * boltz β (put tree U) ∂(haarConfigG su2 (Site := X)) :=
  fixed (weightV_cont β γ V) fun g U hg => by
    have b : boltz β (gaugeAction g U) = boltz β U := by unfold boltz; rw [wilsonAction_gauge]
    rw [b, pinV_inv V g U hg]

lemma frzV_pos (β γ : ℝ) (V : Big X) : 0 < frzV β γ V := by
  have c1 : Continuous fun U : GaugeConfig su2 X => -(γ * pinV V U) + -wilsonAction β U := (continuous_const.mul (pinV_cont V)).neg.add (continuous_wilsonAction β).neg
  have e : frzV β γ V = ∫ U, Real.exp (-(γ * pinV V U) + -wilsonAction β U) ∂(haarConfigG su2 (Site := X)) := by
    unfold frzV boltz; simp only [← Real.exp_add]
  rw [e]
  haveI : IsProbabilityMeasure (haarConfigG su2 (Site := X)) := by unfold haarConfigG; infer_instance
  exact integral_exp_pos (ci (Real.continuous_exp.comp c1))

/-- The action with the coarse field. -/
def actV (g : ℝ) (V : Big X) (U : GaugeConfig su2 X) : ℝ := (∑ p, plaqTerm (put tree U) p) + g * pinV V (put tree U) + ∑ l, if tree l then gap (U l) else 0

lemma actV_act (g : ℝ) (V : Big X) (U : GaugeConfig su2 X) : actV g V U = act g U - g * pin corner (put tree U) + g * pinV V (put tree U) := by unfold actV act; ring

lemma actV_cont (g : ℝ) (V : Big X) : Continuous (actV g V) := by
  have : actV g V = fun U => act g U - g * pin corner (put tree U) + g * pinV V (put tree U) := funext fun U => actV_act g V U
  rw [this]
  exact ((act_cont g).sub (continuous_const.mul ((pin_cont _).comp (put_cont _)))).add (continuous_const.mul ((pinV_cont V).comp (put_cont _)))

theorem actV_frz (g β : ℝ) (V : Big X) : ∫ U, Real.exp (-(β * actV g V U)) ∂(haarConfigG su2 (Site := X)) = one β ^ Fintype.card {l : Link X // tree l} * frzV β (g * β) V := by
  rw [fixedV, one, ← indep tree (f := fun U => Real.exp (-(g * β * pinV V U)) * boltz β U) (h := fun W => Real.exp (-(β * gap W))) (weightV_cont β (g * β) V) (Real.continuous_exp.comp (continuous_const.mul gap_cont).neg)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have p : ∏ l, (if tree l then Real.exp (-(β * gap (U l))) else 1) = Real.exp (-(β * ∑ l, if tree l then gap (U l) else 0)) := by
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  show Real.exp (-(β * actV g V U)) = Real.exp (-(g * β * pinV V (put tree U))) * boltz β (put tree U) * ∏ l, (if tree l then Real.exp (-(β * gap (U l))) else 1)
  rw [p]
  unfold boltz wilsonAction actV
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- How far the coarse field is from 1. -/
def size (V : Big X) : ℝ := ∑ x, ∑ μ : Fin 4, if corner x then gap (V x μ) else 0

/-- The action holds every link, up to the size of the coarse field. -/
theorem actV_low {g : ℝ} (g0 : 0 < g) (V : Big X) (U : GaugeConfig su2 X) : (kap g)⁻¹ / 2 * ∑ l, gap (U l) ≤ actV g V U + g * size V := by
  have a := act_low g0 U
  have p : pin corner (put tree U) ≤ 2 * pinV V (put tree U) + 2 * size V := by
    unfold pin pinV size
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun μ _ => ?_
    split_ifs
    · rw [tt_gap, tt_gap, gap_far, gap_far, gap_far]
      set A := put tree U ⟨x, μ⟩ * put tree U ⟨Lattice4D.shift x μ, μ⟩
      have t := far_mul (A * (V x μ)⁻¹) (V x μ)
      rw [inv_mul_cancel_right] at t
      have n := far_nonneg A
      nlinarith [sq_nonneg (far (A * (V x μ)⁻¹) - far (V x μ))]
    · simp
  have r : 0 ≤ act g U - g * pin corner (put tree U) := by
    have e : act g U - g * pin corner (put tree U) = (∑ p, plaqTerm (put tree U) p) + ∑ l, if tree l then gap (U l) else 0 := by unfold act; ring
    rw [e]
    refine add_nonneg (sum_nonneg fun p _ => ?_) (sum_nonneg fun l _ => ?_)
    · rw [plaq_gap]; exact gap_nonneg _
    · split_ifs; exacts [gap_nonneg _, le_rfl]
  have p' := mul_le_mul_of_nonneg_left p g0.le
  rw [actV_act]
  nlinarith

section Limit
variable {α : Type} {m : Filter α} {r : α → ℝ} (hr : Tendsto r m (𝓝[>] 0))
include hr

/-- The action near the identity, with a coarse field that leaves 1 in the direction `v`. -/
theorem actV_lim (g : ℝ) {V : α → Big X} {v : Crs X} (hV : ∀ x μ, Tan m r (fun a => V a x μ) (v x μ)) (U : α → GaugeConfig su2 X) (y : Fld X) (h : ∀ l, Tan m r (fun a => U a l) fun i => y (l, i)) :
    Tendsto (fun a => (r a ^ 2)⁻¹ * actV g (V a) (U a)) m (𝓝 ((form g y y - 2 * cr g v y + nv g v) / 2)) := by
  have w : ∀ x μ, Tan m r (fun a => put tree (U a) ⟨x, μ⟩) (cl y x μ) := fun x μ => by
    by_cases t : tree (⟨x, μ⟩ : Link X)
    · have e1 : (fun a => put tree (U a) ⟨x, μ⟩) = fun _ => 1 := funext fun s => if_pos t
      have e2 : cl y x μ = 0 := funext fun i => if_pos t
      rw [e1, e2]; exact Tan.one
    · have e1 : (fun a => put tree (U a) ⟨x, μ⟩) = fun a => U a ⟨x, μ⟩ := funext fun s => if_neg t
      have e2 : cl y x μ = fun i => y (⟨x, μ⟩, i) := funext fun i => if_neg t
      rw [e1, e2]; exact h _
  have p1 : ∀ x μ, Tendsto (fun a => (r a ^ 2)⁻¹ * if corner x then tt (put tree (U a) ⟨x, μ⟩ * put tree (U a) ⟨Lattice4D.shift x μ, μ⟩) else 0) m (𝓝 (if corner x then (∑ i, pa y x μ i ^ 2) / 2 else 0)) := fun x μ => by
    by_cases q : corner x
    · simp only [if_pos q, tt_gap]; exact ((w x μ).mul hr (w (Lattice4D.shift x μ) μ)).gap
    · simp only [if_neg q, mul_zero]; exact tendsto_const_nhds
  have p2 : ∀ x μ, Tendsto (fun a => (r a ^ 2)⁻¹ * if corner x then tt (put tree (U a) ⟨x, μ⟩ * put tree (U a) ⟨Lattice4D.shift x μ, μ⟩ * (V a x μ)⁻¹) else 0) m (𝓝 (if corner x then (∑ i, (pa y x μ i - v x μ i) ^ 2) / 2 else 0)) := fun x μ => by
    by_cases q : corner x
    · simp only [if_pos q, tt_gap]
      have a := (((w x μ).mul hr (w (Lattice4D.shift x μ) μ)).mul hr ((hV x μ).inv hr)).gap
      exact a
    · simp only [if_neg q, mul_zero]; exact tendsto_const_nhds
  have s1 := (tendsto_finsetSum univ fun x _ => tendsto_finsetSum univ fun μ _ => p1 x μ).const_mul g
  have s2 := (tendsto_finsetSum univ fun x _ => tendsto_finsetSum univ fun μ _ => p2 x μ).const_mul g
  have all := ((act_lim g hr U y h).sub s1).add s2
  have i1 : ∀ (p : Prop) [Decidable p] (f : Fin 3 → ℝ), (if p then (∑ i, f i) / 2 else 0) = (if p then ∑ i, f i else 0) / 2 := fun p _ f => by split_ifs <;> simp
  have rhs : (form g y y - 2 * cr g v y + nv g v) / 2 = form g y y / 2 - g * (∑ x, ∑ μ : Fin 4, if corner x then (∑ i, pa y x μ i ^ 2) / 2 else 0) + g * ∑ x, ∑ μ : Fin 4, if corner x then (∑ i, (pa y x μ i - v x μ i) ^ 2) / 2 else 0 := by
    have b : fB y = ∑ x, ∑ μ : Fin 4, if corner x then ∑ i, pa y x μ i ^ 2 else 0 := by
      unfold fB
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun μ _ => ?_
      split_ifs <;> simp
    rw [full_form, b]
    simp only [i1, ← sum_div]; ring
  rw [rhs]
  refine all.congr fun a => ?_
  rw [actV_act]
  unfold pin pinV
  simp only [← mul_sum]; ring

lemma size_lim {V : α → Big X} {v : Crs X} (hV : ∀ x μ, Tan m r (fun a => V a x μ) (v x μ)) : ∃ D : ℝ, ∀ᶠ a in m, size (V a) ≤ D * r a ^ 2 := by
  have p : ∀ x μ, Tendsto (fun a => (r a ^ 2)⁻¹ * if corner x then gap (V a x μ) else 0) m (𝓝 (if corner x then (∑ i, v x μ i ^ 2) / 2 else 0)) := fun x μ => by
    by_cases q : corner x
    · simp only [if_pos q]; exact (hV x μ).gap
    · simp only [if_neg q, mul_zero]; exact tendsto_const_nhds
  have s := tendsto_finsetSum univ fun x _ => tendsto_finsetSum univ fun μ _ => p x μ
  refine ⟨(∑ x, ∑ μ : Fin 4, if corner x then (∑ i, v x μ i ^ 2) / 2 else 0) + 1, ?_⟩
  filter_upwards [s.eventually_lt_const (lt_add_one _), hr.eventually self_mem_nhdsWithin] with a ha r0
  have r0' : 0 < r a := r0
  simp only [← mul_sum] at ha
  rw [inv_mul_lt_iff₀ (by positivity)] at ha
  unfold size; rw [mul_comm]; exact ha.le
end Limit

lemma gs_field {g : ℝ} (g0 : 0 < g) (v : Crs X) : ∫ w : Fld X, Real.exp (-((form g w w - 2 * cr g v w + nv g v) / 2)) = gs (op (X := X) g) * Real.exp (-(en g v / 2)) := by
  have e : ∀ w : Fld X, Real.exp (-((form g w w - 2 * cr g v w + nv g v) / 2)) = (fun u : Fld X => Real.exp (-(form g u u / 2))) (w - (sol g v).ofLp) * Real.exp (-(en g v / 2)) := fun w => by
    rw [square g0]
    show _ = Real.exp _ * _
    rw [← Real.exp_add]; congr 1; ring
  simp only [e]
  rw [integral_mul_const, integral_sub_right_eq_self (fun u : Fld X => Real.exp (-(form g u u / 2))), gs_flat]

lemma cr_cont (g : ℝ) (v : Crs X) : Continuous fun w : Fld X => cr g v w := LinearMap.continuous_of_finiteDimensional _

/-- **The blocked weight of a moving coarse field at weak coupling.** -/
theorem flat_field {g : ℝ} (g0 : 0 < g) {α : Type} {m : Filter α} [m.IsCountablyGenerated] {b : α → ℝ} (hb : Tendsto b m atTop) {V : α → Big X} {v : Crs X}
    (hV : ∀ x μ, Tan m (fun a => (√(b a))⁻¹) (fun a => V a x μ) (v x μ)) :
    Tendsto (fun a => one (b a) ^ Fintype.card {l : Link X // tree l} * frzV (b a) (g * b a) (V a) / per (b a) ^ Fintype.card (Link X)) m (𝓝 (gs (op (X := X) g) * Real.exp (-(en g v / 2)))) := by
  have t : Tendsto (fun a => (√(b a))⁻¹) m (𝓝[>] 0) := (tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop).comp hb
  obtain ⟨D, hD⟩ := size_lim t hV
  have hi : Integrable fun w : Fld X => Real.exp (-((form g w w - 2 * cr g v w + nv g v) / 2)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [gs_field g0]; exact (mul_pos (gs_pos g0) (Real.exp_pos _)).ne'
  have hq : Continuous fun w : Fld X => form g w w - 2 * cr g v w + nv g v := ((form_cont g).sub (continuous_const.mul (cr_cont g v))).add continuous_const
  have l := laplace_family (L := Link X) (q := fun w : Fld X => form g w w - 2 * cr g v w + nv g v) t (fun a => actV_cont g (V a)) (half_pos (inv_pos.2 (kap_pos g0))) (D := g * D)
    (by
      filter_upwards [hD] with a ha U
      have := mul_le_mul_of_nonneg_left ha g0.le
      have k := actV_low g0 (V a) U
      nlinarith)
    hq hi (fun U y h => actV_lim t g hV U y h)
  rw [gs_field g0] at l
  refine l.congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with a ha
  have e : ((√(b a))⁻¹ ^ 2)⁻¹ = b a := by rw [inv_pow, inv_inv, Real.sq_sqrt ha.le]
  rw [e]
  have k := actV_frz (X := X) g (b a) (V a)
  unfold haarConfigG at k
  rw [k]; rfl

/-- **The energy of a coarse field.** For `β → ∞` the blocked weight of a field that leaves 1 in the direction `v` at the speed `β ^ (-1/2)`, divided by the weight at 1, tends to `exp(-en/2)`. -/
theorem energy {g : ℝ} (g0 : 0 < g) {α : Type} {m : Filter α} [m.IsCountablyGenerated] {b : α → ℝ} (hb : Tendsto b m atTop) {V : α → Big X} {v : Crs X}
    (hV : ∀ x μ, Tan m (fun a => (√(b a))⁻¹) (fun a => V a x μ) (v x μ)) :
    Tendsto (fun a => frzV (b a) (g * b a) (V a) / frzV (b a) (g * b a) (1 : Big X)) m (𝓝 (Real.exp (-(en g v / 2)))) := by
  have a1 := flat_field g0 hb hV
  have a2 := flat_field (X := X) g0 hb (V := fun _ => 1) (v := 0) fun x μ => Tan.one
  have z : en g (0 : Crs X) = 0 := by
    have c : cr g (0 : Crs X) = 0 := LinearMap.ext fun u => by rw [cr_apply]; unfold cloc; simp
    unfold en nv vloc; rw [c]; simp
  rw [z, zero_div, neg_zero, Real.exp_zero, mul_one] at a2
  have q := a1.div a2 (gs_pos g0).ne'
  rw [mul_div_cancel_left₀ _ (gs_pos g0).ne'] at q
  refine q.congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with a ha
  have u : 0 < per (b a) := unit_pos (inv_pos.2 (Real.sqrt_pos.2 ha))
  have o := one_pos (b a)
  have f := frzV_pos (b a) (g * b a) (1 : Big X)
  show (one (b a) ^ Fintype.card {l : Link X // tree l} * frzV (b a) (g * b a) (V a) / per (b a) ^ Fintype.card (Link X)) / (one (b a) ^ Fintype.card {l : Link X // tree l} * frzV (b a) (g * b a) (1 : Big X) / per (b a) ^ Fintype.card (Link X)) = _
  rw [div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ (by positivity)]

section Cover
variable {Y : Type} [Lattice4D Y] [Chess Y] [Fintype Y] [DecidableEq Y] {n : ℕ} (C : Cover X Y n)

/-- The same coarse gauge field on the longer torus. -/
def _root_.YMGap.Form.Cover.lift (V : Big X) : Big Y := fun y => V (C.π y)

/-- The number of the box with the coarse field `V`. -/
def num (g β : ℝ) (V : Big X) : ℝ := 2 * Real.log (frzV β (g * β) V) - Real.log (frzV β (g * β) (C.lift V))

/-- The Gaussian number. -/
def gnum (X Y : Type) [Lattice4D X] [Chess X] [Fintype X] [DecidableEq X] [Lattice4D Y] [Chess Y] [Fintype Y] [DecidableEq Y] (g : ℝ) : ℝ := 2 * Real.log (gs (op (X := X) g)) - Real.log (gs (op (X := Y) g))

/-- **The limit of the number does not depend on the coarse field.** -/
theorem deep_field {g : ℝ} (g0 : 0 < g) {α : Type} {m : Filter α} [m.IsCountablyGenerated] {b : α → ℝ} (hb : Tendsto b m atTop) {V : α → Big X} {v : Crs X}
    (hV : ∀ x μ, Tan m (fun a => (√(b a))⁻¹) (fun a => V a x μ) (v x μ)) : Tendsto (fun a => num C g (b a) (V a)) m (𝓝 (gnum X Y g)) := by
  have px := mul_pos (gs_pos (X := X) g0) (Real.exp_pos (-(en g v / 2)))
  have py := mul_pos (gs_pos (X := Y) g0) (Real.exp_pos (-(en g (C.up v) / 2)))
  have a := ((flat_field g0 hb hV).log px.ne').const_mul 2
  have b' := (flat_field (X := Y) g0 hb (V := fun a => C.lift (V a)) (v := C.up v) fun y μ => hV (C.π y) μ).log py.ne'
  have l := a.sub b'
  have e : 2 * Real.log (gs (op (X := X) g) * Real.exp (-(en g v / 2))) - Real.log (gs (op (X := Y) g) * Real.exp (-(en g (C.up v) / 2))) = gnum X Y g := by
    rw [Real.log_mul (gs_pos g0).ne' (Real.exp_pos _).ne', Real.log_mul (gs_pos g0).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, en_up C g0]
    unfold gnum; ring
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with a ha
  have u : 0 < per (b a) := unit_pos (inv_pos.2 (Real.sqrt_pos.2 ha))
  have o := one_pos (b a)
  have fx := frzV_pos (b a) (g * b a) (V a)
  have fy := frzV_pos (b a) (g * b a) (C.lift (V a))
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) fx.ne', Real.log_mul (by positivity) fy.ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, card_up C, tree_up C]
  unfold num; ring
end Cover

/-! ## One `β₀` for all coarse fields of the natural size -/

/-- The three coordinates of an element of SU(2). -/
def crd (U : su2.carrier) : Fin 3 → ℝ := ![((U : M2) 0 0).im, ((U : M2) 1 0).re, ((U : M2) 1 0).im]

lemma crd_split (U : su2.carrier) : (U : M2) - 1 = im (crd U) - ((gap U : ℝ) : ℂ) • (1 : M2) ∧ ∀ i, crd U i ^ 2 ≤ 2 * gap U := by
  obtain ⟨y, hy, e⟩ := exists_mat U
  have g1 : gap U = 1 - y 0 := by unfold gap; rw [e, Matrix.trace_fin_two]; simp [mat]
  have c : crd U = ![y 1, y 2, y 3] := by unfold crd; rw [e]; simp [mat]
  constructor
  · rw [c, g1, e]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [im, mat]
  · rw [c, g1]
    unfold r2 at hy
    have h1 : y 0 ≤ 1 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    intro i
    fin_cases i
    · show y 1 ^ 2 ≤ _; nlinarith [sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (1 - y 0)]
    · show y 2 ^ 2 ≤ _; nlinarith [sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (1 - y 0)]
    · show y 3 ^ 2 ≤ _; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (1 - y 0)]

lemma im_smul (c : ℝ) (y : Fin 3 → ℝ) : im (fun i => c * y i) = ((c : ℝ) : ℂ) • im y := by
  unfold im mat
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

lemma im_cont : Continuous im := mat_cont.comp (continuous_pi fun i => by
  fin_cases i
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2)

/-- **The Drift Theorem.** For every `R` and `ε` there is one `β₀` such that for all `β ≥ β₀` and all coarse fields with `β (1 - Re tr V / 2) ≤ R` on each link, the number of the box differs from the Gaussian number by less than `ε`. -/
theorem drift {Y : Type} [Lattice4D Y] [Chess Y] [Fintype Y] [DecidableEq Y] {n : ℕ} (C : Cover X Y n) {g : ℝ} (g0 : 0 < g) (R : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ β₀, ∀ β ≥ β₀, ∀ V : Big X, (∀ x μ, β * gap (V x μ) ≤ R) → |num C g β V - gnum X Y g| < ε := by
  by_contra con
  push Not at con
  set Bad : ℝ → Big X → Prop := fun β V => (∀ x μ, β * gap (V x μ) ≤ R) ∧ ε ≤ |num C g β V - gnum X Y g| with hBad
  have pick : ∀ β, ∃ V, (∃ V, Bad β V) → Bad β V := fun β => by
    by_cases h : ∃ V, Bad β V
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun q => absurd q h⟩
  choose V hV using pick
  set B : Set ℝ := {β | 0 < β ∧ Bad β (V β)} with hB
  have freq : ∃ᶠ β in atTop, β ∈ B := by
    rw [frequently_atTop]
    intro a
    obtain ⟨β, hβ, V', h⟩ := con (max a 1)
    exact ⟨β, (le_max_left _ _).trans hβ, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hβ), hV β ⟨V', h⟩⟩
  haveI n0 : NeBot (atTop ⊓ 𝓟 B) := frequently_mem_iff_neBot.1 freq
  set u : ℝ → Crs X := fun β x μ i => √β * crd (V β x μ) i with hu
  set K : Set (Crs X) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-√(2 * R)) √(2 * R) with hK
  have cK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have inK : map u (atTop ⊓ 𝓟 B) ≤ 𝓟 K := by
    rw [le_principal_iff, Filter.mem_map]
    filter_upwards [mem_inf_of_right (mem_principal_self B)] with β hβ
    intro x _ μ _ i _
    have a := (crd_split (V β x μ)).2 i
    have b := hβ.2.1 x μ
    have c : (√β * crd (V β x μ) i) ^ 2 ≤ 2 * R := by
      rw [mul_pow, Real.sq_sqrt hβ.1.le]
      nlinarith [mul_le_mul_of_nonneg_left a hβ.1.le]
    exact Set.mem_Icc.2 (abs_le.1 (Real.abs_le_sqrt c))
  obtain ⟨v, -, hv⟩ := cK inK
  set l := comap u (𝓝 v) ⊓ (atTop ⊓ 𝓟 B) with hl
  haveI nl : NeBot l := by
    have : NeBot (map u l) := by rw [hl, Filter.push_pull']; exact hv
    exact NeBot.of_map this
  have lB : ∀ᶠ β in l, β ∈ B := mem_inf_of_right (mem_inf_of_right (mem_principal_self B))
  have lT : Tendsto (fun β : ℝ => β) l atTop := inf_le_right.trans inf_le_left
  have lu : Tendsto u l (𝓝 v) := tendsto_comap.mono_left inf_le_left
  have rt : Tendsto (fun β : ℝ => R / √β) l (𝓝 0) := (Real.tendsto_sqrt_atTop.comp lT).const_div_atTop R
  have tan : ∀ x μ, Tan l (fun β => (√β)⁻¹) (fun β => V β x μ) (v x μ) := fun x μ => by
    have a : Tendsto (fun β => im (u β x μ)) l (𝓝 (im (v x μ))) := (im_cont.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lu x) μ)
    have b : Tendsto (fun β => √β * gap (V β x μ)) l (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun β => mul_nonneg (Real.sqrt_nonneg _) (gap_nonneg _)) ?_ rt
      filter_upwards [lB] with β hβ
      have s := Real.sqrt_pos.2 hβ.1
      rw [le_div_iff₀ s]
      have := hβ.2.1 x μ
      have e := Real.mul_self_sqrt hβ.1.le
      calc √β * gap (V β x μ) * √β = √β * √β * gap (V β x μ) := by ring
        _ = β * gap (V β x μ) := by rw [e]
        _ ≤ R := this
    have c : Tendsto (fun β => ((√β * gap (V β x μ) : ℝ) : ℂ) • (1 : M2)) l (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp b).smul_const (1 : M2)
      rw [Complex.ofReal_zero, zero_smul] at this; exact this
    have d := a.sub c
    rw [sub_zero] at d
    refine d.congr fun β => ?_
    rw [inv_inv, (crd_split (V β x μ)).1, smul_sub, smul_smul, ← Complex.ofReal_mul]
    congr 1
    exact im_smul _ _
  have fin := Metric.tendsto_nhds.1 (deep_field C g0 lT tan) ε ε0
  obtain ⟨β, h1, h2⟩ := (fin.and lB).exists
  rw [Real.dist_eq] at h1
  exact absurd h1 (not_lt.2 h2.2.2)

end YMGap.Deep

namespace YMGap.Weak
open YMGap.Tree YMGap.Form YMGap.Deep YMGap.Ball Chess

instance halfNe (L : ℕ) [NeZero L] : ∀ ν, NeZero (half L ν) := fun ν => ⟨by have := NeZero.ne L; fin_cases ν <;> simp [half] <;> omega⟩
instance fullNe (L : ℕ) [NeZero L] : ∀ ν, NeZero (full L ν) := fun ν => ⟨by have := NeZero.ne L; fin_cases ν <;> simp [full] <;> omega⟩
instance halfEven (L : ℕ) : Even4 (half L) := ⟨fun ν => by fin_cases ν <;> exact Dvd.intro_left _ rfl⟩
instance fullEven (L : ℕ) : Even4 (full L) := ⟨fun ν => by fin_cases ν <;> exact Dvd.intro_left _ rfl⟩

/-- The box of twice the length covers the box. -/
def wrap (L : ℕ) [NeZero L] : Cover (QTorus (half L)) (QTorus (full L)) (L * 2 * 2) :=
  double (N := half L) (N' := full L) (by show 2 * L * 2 * 2 = 2 * (L * 2 * 2); ring) fun ν hν => by
    fin_cases ν
    · exact absurd rfl hν
    · rfl
    · rfl
    · rfl

lemma wrap_gauss {g : ℝ} (g0 : 0 < g) (L : ℕ) [NeZero L] : |gnum (QTorus (half L)) (QTorus (full L)) g| ≤ tail g L := by
  have l0 := Nat.pos_of_ne_zero (NeZero.ne L)
  have sm := gauss_small (wrap L) g0 (n := 2 * L - 1) (by omega)
  have cd : (Fintype.card (Link (QTorus (half L)) × Fin 3) : ℝ) = 24576 * (L : ℝ) ^ 4 := by
    rw [Fintype.card_prod, card_link, Fintype.card_pi, Fin.prod_univ_four]
    simp only [ZMod.card, Fintype.card_fin]
    show ((4 * (L * 2 * 2 * (2 * L * 2 * 2) * (2 * L * 2 * 2) * (2 * L * 2 * 2)) * 3 : ℕ) : ℝ) = _
    push_cast
    ring
  rw [cd, show 2 * L - 1 + 1 = 2 * L by omega] at sm
  refine sm.trans_eq ?_
  unfold tail; ring

/-- **All coarse fields of the natural size pass.** For every `g > 0` there is one size `L ≥ 256` such that for every `R` there is a `β₀`: for all `β ≥ β₀` and all coarse fields `V` of SU(2) on the box with `β (1 - Re tr V / 2) ≤ R` on each link, `2 log Z(V) - log Z(V, V)` is at most `0.058` in absolute value. Here `Z(V, V)` is the blocked weight on the box of twice the length with two copies of `V`. -/
theorem drift_pass {g : ℝ} (g0 : 0 < g) : ∃ (L : ℕ) (_ : NeZero L), 256 ≤ L ∧ ∀ R : ℝ, ∃ β₀, ∀ β ≥ β₀, ∀ V : Big (QTorus (half L)), (∀ x μ, β * gap (V x μ) ≤ R) → |num (wrap L) g β V| ≤ 0.058 := by
  have a := (tail_lim g0).eventually_lt_const (show (0 : ℝ) < 0.05 by norm_num)
  obtain ⟨L, h1, h2⟩ := (a.and (eventually_ge_atTop 256)).exists
  haveI : NeZero L := ⟨by omega⟩
  refine ⟨L, inferInstance, h2, fun R => ?_⟩
  obtain ⟨β₀, h⟩ := drift (wrap L) g0 R (ε := 0.008) (by norm_num)
  refine ⟨β₀, fun β hβ V hV => ?_⟩
  have b := h β hβ V hV
  have c := wrap_gauss g0 L
  have d := abs_sub_abs_le_abs_sub (num (wrap L) g β V) (gnum (QTorus (half L)) (QTorus (full L)) g)
  linarith

end YMGap.Weak
end
#print axioms YMGap.Deep.energy
#print axioms YMGap.Deep.drift
#print axioms YMGap.Weak.drift_pass

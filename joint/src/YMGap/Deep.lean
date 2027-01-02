import YMGap.Form
import YMGap.Shrink

/-! # The frozen step of SU(2) at weak coupling

The frozen partition function in the gauge of the trees, with one more factor for each tree link, has the form of the Laplace theorem. The extra factors cancel in the number of a box. So for `β → ∞` with `γ = g β` the number of a frozen box tends to that of the Gaussian form (`deep`). -/

set_option autoImplicit false
open MeasureTheory Filter Topology Finset YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
open YangMillsMassGap.G5A.UGroup (su2)
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace YMGap.Deep
open YMGap.Tree YMGap.Form YMGap.Ball YMGap.Frozen YMGap.Layers YMGap.Gauss Chess

variable {X : Type} [Lattice4D X] [Chess X] [Fintype X] [DecidableEq X]

lemma tt_gap (U : su2.carrier) : tt U = gap U := by
  show 1 - (Matrix.trace (U : M2)).re / ((2 : ℕ) : ℝ) = 1 - (Matrix.trace (U : M2)).re / 2
  norm_num

/-- The holonomy of a plaquette with any two directions. -/
def hol (V : GaugeConfig su2 X) (x : X) (μ ν : Fin 4) : su2.carrier := V ⟨x, μ⟩ * V ⟨Lattice4D.shift x μ, ν⟩ * (V ⟨Lattice4D.shift x ν, μ⟩)⁻¹ * (V ⟨x, ν⟩)⁻¹

lemma plaq_gap (V : GaugeConfig su2 X) (p : Plaquette X) : plaqTerm V p = gap (hol V p.site p.dir1 p.dir2) := by
  show 1 - _ / ((2 : ℕ) : ℝ) = 1 - _ / 2
  norm_num; rfl

lemma sum_plaq (f : X → Fin 4 → Fin 4 → ℝ) : ∑ p : Plaquette X, f p.site p.dir1 p.dir2 = ∑ x, ∑ μ, ∑ ν, if μ < ν then f x μ ν else 0 := by
  rw [← (plaqEquiv X).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have a : ∑ d : {d : Fin 4 × Fin 4 // d.1 < d.2}, f x d.1.1 d.1.2 = ∑ d : Fin 4 × Fin 4, if d.1 < d.2 then f x d.1 d.2 else 0 := by
    rw [← sum_filter]
    exact (sum_subtype (univ.filter fun d : Fin 4 × Fin 4 => d.1 < d.2) (by simp) fun d => f x d.1 d.2).symm
  rw [Fintype.sum_prod_type] at a
  exact a

lemma sum_link (f : Link X → ℝ) : ∑ l, f l = ∑ x, ∑ μ : Fin 4, f ⟨x, μ⟩ := by
  rw [← (linkEq' X).symm.sum_comp, Fintype.sum_prod_type]; rfl

/-- The frozen action in the gauge of the trees, with one factor for each tree link. -/
def act (g : ℝ) (U : GaugeConfig su2 X) : ℝ := (∑ p, plaqTerm (put tree U) p) + g * pin corner (put tree U) + ∑ l, if tree l then gap (U l) else 0

lemma act_cont (g : ℝ) : Continuous (act (X := X) g) := by
  refine ((continuous_finsetSum _ fun p _ => (continuous_plaqTerm p).comp (put_cont _)).add (continuous_const.mul ((pin_cont _).comp (put_cont _)))).add (continuous_finsetSum _ fun l _ => ?_)
  by_cases h : tree l
  · simp only [if_pos h]; exact gap_cont.comp (continuous_apply l)
  · simp only [if_neg h]; exact continuous_const

lemma act_parts (g : ℝ) (U : GaugeConfig su2 X) : act g U = (∑ x, ∑ μ, ∑ ν, if μ < ν then gap (hol (put tree U) x μ ν) else 0) + g * (∑ x, ∑ μ : Fin 4, if corner x then gap (put tree U ⟨x, μ⟩ * put tree U ⟨Lattice4D.shift x μ, μ⟩) else 0) + ∑ x, ∑ μ : Fin 4, if tree (⟨x, μ⟩ : Link X) then gap (U ⟨x, μ⟩) else 0 := by
  unfold act pin
  simp only [plaq_gap, tt_gap]
  rw [sum_plaq fun x μ ν => gap (hol (put tree U) x μ ν), sum_link]

lemma hol_symm (V : GaugeConfig su2 X) (x : X) (μ ν : Fin 4) : far (hol V x μ ν) = far (hol V x ν μ) := by
  rw [← far_inv]; congr 1; unfold hol; group

/-- **The action holds every link.** -/
theorem act_low {g : ℝ} (g0 : 0 < g) (U : GaugeConfig su2 X) : (kap g)⁻¹ * ∑ l, gap (U l) ≤ act g U := by
  rw [inv_mul_le_iff₀ (kap_pos g0), act_parts]
  set V := put tree U with hV
  have h := hold2 (X := X) (δ := fun x μ => far (V ⟨x, μ⟩)) (P := fun x μ ν => far (hol V x μ ν)) (R := fun x μ => far (V ⟨x, μ⟩ * V ⟨Lattice4D.shift x μ, μ⟩)) (fun _ _ => far_nonneg _) (fun _ _ _ => far_nonneg _) (fun _ _ => far_nonneg _)
    (fun x μ ν => hol_symm V x μ ν) (fun x μ t => by
      have : V ⟨x, μ⟩ = 1 := if_pos t
      show far (V ⟨x, μ⟩) = 0
      rw [this, far_one])
    (fun x μ ν _ => by
      have e : V ⟨Lattice4D.shift x ν, μ⟩ = (V ⟨x, ν⟩)⁻¹ * ((hol V x μ ν)⁻¹ * (V ⟨x, μ⟩ * V ⟨Lattice4D.shift x μ, ν⟩)) := by unfold hol; group
      show far (V ⟨Lattice4D.shift x ν, μ⟩) ≤ far (V ⟨x, μ⟩) + far (V ⟨Lattice4D.shift x μ, ν⟩) + far (V ⟨x, ν⟩) + far (hol V x μ ν)
      rw [e]
      have a1 := far_mul (V ⟨x, ν⟩)⁻¹ ((hol V x μ ν)⁻¹ * (V ⟨x, μ⟩ * V ⟨Lattice4D.shift x μ, ν⟩))
      have a2 := far_mul (hol V x μ ν)⁻¹ (V ⟨x, μ⟩ * V ⟨Lattice4D.shift x μ, ν⟩)
      have a3 := far_mul (V ⟨x, μ⟩) (V ⟨Lattice4D.shift x μ, ν⟩)
      rw [far_inv] at a1 a2
      linarith)
    (fun x μ _ => by
      have e : V ⟨Lattice4D.shift x μ, μ⟩ = (V ⟨x, μ⟩)⁻¹ * (V ⟨x, μ⟩ * V ⟨Lattice4D.shift x μ, μ⟩) := by group
      have a := far_mul (V ⟨x, μ⟩)⁻¹ (V ⟨x, μ⟩ * V ⟨Lattice4D.shift x μ, μ⟩)
      rw [← e, far_inv] at a; exact a)
  have f4 : ∀ W : su2.carrier, far W ^ 2 = 4 * gap W := fun W => by rw [gap_far]; ring
  have i4 : ∀ (p : Prop) [Decidable p] (a : ℝ), (if p then 4 * a else 0) = 4 * if p then a else 0 := fun p _ a => by split_ifs <;> simp
  simp only [f4, i4, ← mul_sum] at h
  have s : ∑ l, gap (U l) = (∑ x, ∑ μ : Fin 4, if tree (⟨x, μ⟩ : Link X) then gap (U ⟨x, μ⟩) else 0) + ∑ x, ∑ μ : Fin 4, gap (V ⟨x, μ⟩) := by
    rw [sum_link, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun μ _ => ?_
    have one : gap 1 = 0 := by rw [gap_far, far_one]; norm_num
    rw [hV]; unfold put
    by_cases t : tree (⟨x, μ⟩ : Link X)
    · rw [if_pos t, if_pos t, one, add_zero]
    · rw [if_neg t, if_neg t, zero_add]
  rw [s]
  refine weigh g0 ?_ ?_ ?_ (by linarith)
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs; exacts [gap_nonneg _, le_rfl]
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs; exacts [gap_nonneg _, le_rfl]
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs; exacts [gap_nonneg _, le_rfl]

/-- **The action near the identity.** -/
theorem act_lim (g : ℝ) {α : Type} {m : Filter α} {r : α → ℝ} (hr : Tendsto r m (𝓝[>] 0)) (U : α → GaugeConfig su2 X) (y : Fld X) (h : ∀ l, Tan m r (fun s => U s l) fun i => y (l, i)) :
    Tendsto (fun s => (r s ^ 2)⁻¹ * act g (U s)) m (𝓝 (form g y y / 2)) := by
  have v : ∀ x μ, Tan m r (fun s => put tree (U s) ⟨x, μ⟩) (cl y x μ) := fun x μ => by
    by_cases t : tree (⟨x, μ⟩ : Link X)
    · have e1 : (fun s => put tree (U s) ⟨x, μ⟩) = fun _ => 1 := funext fun s => if_pos t
      have e2 : cl y x μ = 0 := funext fun i => if_pos t
      rw [e1, e2]; exact Tan.one
    · have e1 : (fun s => put tree (U s) ⟨x, μ⟩) = fun s => U s ⟨x, μ⟩ := funext fun s => if_neg t
      have e2 : cl y x μ = fun i => y (⟨x, μ⟩, i) := funext fun i => if_neg t
      rw [e1, e2]; exact h _
  have p1 : ∀ x μ ν, Tendsto (fun s => (r s ^ 2)⁻¹ * if μ < ν then gap (hol (put tree (U s)) x μ ν) else 0) m (𝓝 (if μ < ν then (∑ i, da y x μ ν i ^ 2) / 2 else 0)) := fun x μ ν => by
    by_cases q : μ < ν
    · simp only [if_pos q]
      have a := (((v x μ).mul hr (v (Lattice4D.shift x μ) ν)).mul hr ((v (Lattice4D.shift x ν) μ).inv hr)).mul hr ((v x ν).inv hr)
      have e : cl y x μ + cl y (Lattice4D.shift x μ) ν + -cl y (Lattice4D.shift x ν) μ + -cl y x ν = da y x μ ν := by funext i; simp only [Pi.add_apply, Pi.neg_apply]; unfold da; ring
      rw [e] at a; exact a.gap
    · simp only [if_neg q, mul_zero]; exact tendsto_const_nhds
  have p2 : ∀ x μ, Tendsto (fun s => (r s ^ 2)⁻¹ * if corner x then gap (put tree (U s) ⟨x, μ⟩ * put tree (U s) ⟨Lattice4D.shift x μ, μ⟩) else 0) m (𝓝 (if corner x then (∑ i, pa y x μ i ^ 2) / 2 else 0)) := fun x μ => by
    by_cases q : corner x
    · simp only [if_pos q]; exact ((v x μ).mul hr (v (Lattice4D.shift x μ) μ)).gap
    · simp only [if_neg q, mul_zero]; exact tendsto_const_nhds
  have p3 : ∀ x μ, Tendsto (fun s => (r s ^ 2)⁻¹ * if tree (⟨x, μ⟩ : Link X) then gap (U s ⟨x, μ⟩) else 0) m (𝓝 (if tree (⟨x, μ⟩ : Link X) then (∑ i, y (⟨x, μ⟩, i) ^ 2) / 2 else 0)) := fun x μ => by
    by_cases q : tree (⟨x, μ⟩ : Link X)
    · simp only [if_pos q]; exact (h _).gap
    · simp only [if_neg q, mul_zero]; exact tendsto_const_nhds
  have all := ((tendsto_finsetSum univ fun x _ => tendsto_finsetSum univ fun μ _ => tendsto_finsetSum univ fun ν _ => p1 x μ ν).add
    ((tendsto_finsetSum univ fun x _ => tendsto_finsetSum univ fun μ _ => p2 x μ).const_mul g)).add (tendsto_finsetSum univ fun x _ => tendsto_finsetSum univ fun μ _ => p3 x μ)
  have lhs : ∀ s, (r s ^ 2)⁻¹ * act g (U s) = (∑ x, ∑ μ, ∑ ν, (r s ^ 2)⁻¹ * if μ < ν then gap (hol (put tree (U s)) x μ ν) else 0) + g * (∑ x, ∑ μ : Fin 4, (r s ^ 2)⁻¹ * if corner x then gap (put tree (U s) ⟨x, μ⟩ * put tree (U s) ⟨Lattice4D.shift x μ, μ⟩) else 0) + ∑ x, ∑ μ : Fin 4, (r s ^ 2)⁻¹ * if tree (⟨x, μ⟩ : Link X) then gap (U s ⟨x, μ⟩) else 0 := fun s => by
    rw [act_parts]; simp only [← mul_sum]; ring
  have rhs : form g y y / 2 = (∑ x, ∑ μ, ∑ ν, if μ < ν then (∑ i, da y x μ ν i ^ 2) / 2 else 0) + g * (∑ x, ∑ μ : Fin 4, if corner x then (∑ i, pa y x μ i ^ 2) / 2 else 0) + ∑ x, ∑ μ : Fin 4, if tree (⟨x, μ⟩ : Link X) then (∑ i, y (⟨x, μ⟩, i) ^ 2) / 2 else 0 := by
    have i1 : ∀ (p : Prop) [Decidable p] (f : Fin 3 → ℝ), (if p then (∑ i, f i) / 2 else 0) = (∑ i, if p then f i else 0) / 2 := fun p _ f => by split_ifs <;> simp
    rw [form_parts]
    unfold fA fB fT
    simp only [i1, ← sum_div]
    have c1 : ∑ i : Fin 3, ∑ x, ∑ μ, ∑ ν, (if μ < ν then da y x μ ν i ^ 2 else 0) = ∑ x, ∑ μ, ∑ ν, ∑ i, if μ < ν then da y x μ ν i ^ 2 else 0 := by
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun μ _ => ?_
      rw [sum_comm]
    have c2 : ∑ i : Fin 3, ∑ x, ∑ μ : Fin 4, (if corner x then pa y x μ i ^ 2 else 0) = ∑ x, ∑ μ, ∑ i, if corner x then pa y x μ i ^ 2 else 0 := by
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
    have c3 : ∑ i : Fin 3, ∑ x, ∑ μ : Fin 4, (if tree (⟨x, μ⟩ : Link X) then y (⟨x, μ⟩, i) ^ 2 else 0) = ∑ x, ∑ μ : Fin 4, ∑ i, if tree (⟨x, μ⟩ : Link X) then y (⟨x, μ⟩, i) ^ 2 else 0 := by
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
    rw [c1, c2, c3]; ring
  rw [rhs]
  exact all.congr fun s => (lhs s).symm

/-! ## The factors of the tree links -/

/-- Links that are put to 1 and a factor for each of them are independent. -/
lemma indep (C : Link X → Prop) [DecidablePred C] {f : GaugeConfig su2 X → ℝ} (hf : Continuous f) {h : su2.carrier → ℝ} (hh : Continuous h) :
    ∫ U, f (put C U) * ∏ l, (if C l then h (U l) else 1) ∂(haarConfigG su2 (Site := X)) = (∫ W, h W ∂(haarG su2)) ^ Fintype.card {l // C l} * ∫ U, f (put C U) ∂(haarConfigG su2 (Site := X)) := by
  have mps := (measurePreserving_piEquivPiSubtypeProd (fun _ : Link X => haarG su2) C).symm
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link X => su2.carrier) C
  have pe : ∀ a b, put C (e.symm (a, b)) = put C (e.symm (fun _ => 1, b)) := fun a b => funext fun l => by
    unfold put
    by_cases q : C l
    · rw [if_pos q, if_pos q]
    · rw [if_neg q, if_neg q]
      show (if r : C l then a ⟨l, r⟩ else b ⟨l, r⟩) = if r : C l then (1 : su2.carrier) else b ⟨l, r⟩
      rw [dif_neg q, dif_neg q]
  have pr : ∀ a b, ∏ l, (if C l then h (e.symm (a, b) l) else 1) = ∏ l : {l // C l}, h (a l) := fun a b => by
    rw [← prod_filter, prod_subtype (univ.filter C) (p := C) (by simp)]
    refine prod_congr rfl fun l _ => ?_
    show h (if r : C l.1 then a ⟨l.1, r⟩ else b ⟨l.1, r⟩) = _
    rw [dif_pos l.2]
  have k1 : ∫ U, f (put C U) * ∏ l, (if C l then h (U l) else 1) ∂(haarConfigG su2 (Site := X)) = (∫ a, ∏ l : {l // C l}, h (a l) ∂(Measure.pi fun _ => haarG su2)) * ∫ b, f (put C (e.symm (fun _ => 1, b))) ∂(Measure.pi fun _ => haarG su2) := by
    unfold haarConfigG
    rw [← mps.integral_comp' (g := fun U => f (put C U) * ∏ l, (if C l then h (U l) else 1)), ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    obtain ⟨a, b⟩ := p
    show f (put C (e.symm (a, b))) * ∏ l, (if C l then h (e.symm (a, b) l) else 1) = _
    rw [pe, pr, mul_comm]
  have k2 : ∫ U, f (put C U) ∂(haarConfigG su2 (Site := X)) = ∫ b, f (put C (e.symm (fun _ => 1, b))) ∂(Measure.pi fun _ => haarG su2) := by
    unfold haarConfigG
    rw [← mps.integral_comp' (g := fun U => f (put C U))]
    have := integral_prod_mul (μ := Measure.pi fun _ : {l // C l} => haarG su2) (ν := Measure.pi fun _ : {l // ¬C l} => haarG su2) (fun _ => (1 : ℝ)) fun b => f (put C (e.symm (fun _ => 1, b)))
    simp only [one_mul, integral_const, probReal_univ, one_smul] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    obtain ⟨a, b⟩ := p
    exact congrArg f (pe a b)
  rw [k1, k2, integral_fintype_prod_eq_prod (fun (_ : {l // C l}) W => h W), prod_const, card_univ]

/-- The weight of one tree link. -/
def one (β : ℝ) : ℝ := ∫ W, Real.exp (-(β * gap W)) ∂(haarG su2)

lemma one_pos (β : ℝ) : 0 < one β := integral_exp_pos (ci (Real.continuous_exp.comp (continuous_const.mul gap_cont).neg))

theorem act_frz (g β : ℝ) : ∫ U, Real.exp (-(β * act g U)) ∂(haarConfigG su2 (Site := X)) = one β ^ Fintype.card {l : Link X // tree l} * frz su2 β (g * β) (corner (X := X)) := by
  rw [frozen_fixed, one, ← indep tree (f := fun U => Real.exp (-(g * β * pin corner U)) * boltz β U) (h := fun W => Real.exp (-(β * gap W))) ((Real.continuous_exp.comp (continuous_const.mul (pin_cont _)).neg).mul (Real.continuous_exp.comp (continuous_wilsonAction β).neg)) (Real.continuous_exp.comp (continuous_const.mul gap_cont).neg)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have p : ∏ l, (if tree l then Real.exp (-(β * gap (U l))) else 1) = Real.exp (-(β * ∑ l, if tree l then gap (U l) else 0)) := by
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  show Real.exp (-(β * act g U)) = Real.exp (-(g * β * pin corner (put tree U))) * boltz β (put tree U) * ∏ l, (if tree l then Real.exp (-(β * gap (U l))) else 1)
  rw [p]
  unfold boltz wilsonAction act
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ## The limit -/

lemma gs_flat (g : ℝ) : gs (op (X := X) g) = ∫ w : Fld X, Real.exp (-(form g w w / 2)) := by
  unfold gs
  rw [← (PiLp.volume_preserving_toLp (Link X × Fin 3)).integral_comp (MeasurableEquiv.toLp 2 (Link X × Fin 3 → ℝ)).measurableEmbedding]
  exact integral_congr_ae (Eventually.of_forall fun w => by show Real.exp (-(inner ℝ (op g (WithLp.toLp 2 w)) (WithLp.toLp 2 w) / 2)) = _; rw [op_inner])

lemma gs_pos {g : ℝ} (g0 : 0 < g) : 0 < gs (op (X := X) g) := (gs_log (op_symm g) (inv_pos.2 (kap_pos g0)) (op_low g0)).1

lemma form_cont (g : ℝ) : Continuous fun w : Fld X => form g w w := by
  have : ∀ x μ i, Continuous fun w : Fld X => cl w x μ i := fun x μ i => by
    unfold cl; split_ifs
    · exact continuous_const
    · exact continuous_apply _
  have e : (fun w : Fld X => form g w w) = fun w => fA w + g * fB w + fT w := funext fun w => form_parts g w
  rw [e]
  unfold fA fB fT da pa
  refine ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_).add (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => ?_))).add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => ?_)
  · split_ifs
    · exact ((((this _ _ _).add (this _ _ _)).sub (this _ _ _)).sub (this _ _ _)).pow 2
    · exact continuous_const
  · split_ifs
    · exact ((this _ _ _).add (this _ _ _)).pow 2
    · exact continuous_const
  · split_ifs
    · exact (continuous_apply _).pow 2
    · exact continuous_const

/-- The constant of one link at the coupling `β`. -/
def per (β : ℝ) : ℝ := Ball.unit (√β)⁻¹

theorem flat {g : ℝ} (g0 : 0 < g) : Tendsto (fun β => one β ^ Fintype.card {l : Link X // tree l} * frz su2 β (g * β) (corner (X := X)) / per β ^ Fintype.card (Link X)) atTop (𝓝 (gs (op (X := X) g))) := by
  have hi : Integrable fun w : Fld X => Real.exp (-(form g w w / 2)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [← gs_flat]; exact (gs_pos g0).ne'
  have l := laplace (L := Link X) (act_cont g) (inv_pos.2 (kap_pos g0)) (act_low g0) (form_cont g) hi (act_lim g tendsto_id)
  rw [← gs_flat] at l
  have t : Tendsto (fun β : ℝ => (√β)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop
  refine (l.comp t).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have e : ((√β)⁻¹ ^ 2)⁻¹ = β := by rw [inv_pow, inv_inv, Real.sq_sqrt hβ.le]
  show (∫ U, Real.exp (-(((√β)⁻¹ ^ 2)⁻¹ * act g U)) ∂(Measure.pi fun _ : Link X => haarG su2)) / Ball.unit (√β)⁻¹ ^ Fintype.card (Link X) = _
  rw [e]
  have a := act_frz (X := X) g β
  unfold haarConfigG at a
  rw [a]; rfl

lemma frz_pos {P : X → Prop} [DecidablePred P] (β γ : ℝ) : 0 < frz su2 β γ P := by
  have c1 : Continuous fun U : GaugeConfig su2 X => -(γ * pin P U) + -wilsonAction β U := (continuous_const.mul (pin_cont P)).neg.add (continuous_wilsonAction β).neg
  have e : frz su2 β γ P = ∫ U, Real.exp (-(γ * pin P U) + -wilsonAction β U) ∂(haarConfigG su2 (Site := X)) := by
    unfold frz boltz; simp only [← Real.exp_add]
  rw [e]
  haveI : IsProbabilityMeasure (haarConfigG su2 (Site := X)) := by unfold haarConfigG; infer_instance
  exact integral_exp_pos (ci (Real.continuous_exp.comp c1))

section Up
variable {Y : Type} [Lattice4D Y] [Chess Y] [Fintype Y] [DecidableEq Y] {m : ℕ} (C : Cover X Y m)
include C
lemma card_up : (Fintype.card (Link Y) : ℝ) = 2 * Fintype.card (Link X) := by
  have h1 : ∀ (Z : Type) [Fintype Z], (Fintype.card (Link Z) : ℝ) = ∑ z : Z, (4 : ℝ) := fun Z _ => by
    rw [card_link]; simp; ring
  rw [h1, h1]; exact C.sum fun _ => 4

lemma tree_up : (Fintype.card {l : Link Y // tree l} : ℝ) = 2 * Fintype.card {l : Link X // tree l} := by
  have h1 : ∀ (Z : Type) [Lattice4D Z] [Chess Z] [Fintype Z] [DecidableEq Z], (Fintype.card {l : Link Z // tree l} : ℝ) = ∑ z : Z, ∑ μ : Fin 4, if tree (⟨z, μ⟩ : Link Z) then (1 : ℝ) else 0 := fun Z _ _ _ _ => by
    rw [← sum_link (X := Z) fun l => if tree l then (1 : ℝ) else 0, ← sum_filter, sum_const, Fintype.card_subtype]; simp
  rw [h1, h1]
  have t : ∀ y μ, tree (⟨C.π y, μ⟩ : Link X) ↔ tree (⟨y, μ⟩ : Link Y) := fun y μ => by unfold tree; simp only [C.πo]
  have := C.sum fun x => ∑ μ : Fin 4, if tree (⟨x, μ⟩ : Link X) then (1 : ℝ) else 0
  simp only [t] at this
  exact this
end Up

/-- **The Deep Theorem.** Let `Y` be a box of twice the length. When `β → ∞` with `γ = g β`, the number of the frozen box tends to that of the Gaussian form. -/
theorem deep {Y : Type} [Lattice4D Y] [Chess Y] [Fintype Y] [DecidableEq Y] {m : ℕ} (C : Cover X Y m) {g : ℝ} (g0 : 0 < g) :
    Tendsto (fun β => 2 * Real.log (frz su2 β (g * β) (corner (X := X))) - Real.log (frz su2 β (g * β) (corner (X := Y)))) atTop (𝓝 (2 * Real.log (gs (op (X := X) g)) - Real.log (gs (op (X := Y) g)))) := by
  have a := ((flat (X := X) g0).log (gs_pos g0).ne').const_mul 2
  have b := (flat (X := Y) g0).log (gs_pos g0).ne'
  refine (a.sub b).congr' ?_
  have c1 := card_up C
  have c2 := tree_up C
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have u : 0 < per β := unit_pos (inv_pos.2 (Real.sqrt_pos.2 hβ))
  have o := one_pos β
  have fx : 0 < frz su2 β (g * β) (corner (X := X)) := frz_pos _ _
  have fy : 0 < frz su2 β (g * β) (corner (X := Y)) := frz_pos _ _
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) fx.ne', Real.log_mul (by positivity) fy.ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, c1, c2]
  ring

end YMGap.Deep
end
#print axioms YMGap.Deep.deep

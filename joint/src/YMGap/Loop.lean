import YMGap.Flux

/-! # The twisted box as a trace -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Center YMGap.Flux YMGap.BoxAvg
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Loop

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

lemma sAction_cont : Continuous (sActionG G (S := S)) := by
  unfold sActionG sHol
  exact continuous_finsetSum _ fun q _ => continuous_const.sub ((continuous_reTr.comp (by fun_prop)).div_const _)

lemma tAction_cont : Continuous fun p : (SConfigG G S × SConfigG G S) × TConfigG G S => tAction p.1.1 p.1.2 p.2 := by
  unfold tAction tTerm
  exact continuous_finsetSum _ fun q _ => continuous_const.sub ((continuous_reTr.comp (by fun_prop)).div_const _)

lemma center_cont (z : G.carrier) : Continuous (center (S := S) 0 z) := continuous_pi fun e => continuous_const.mul (continuous_apply e)

lemma tw_cont {n : ℕ} (z : G.carrier) (t : ZMod n) : Continuous (tw (S := S) z t) := by
  unfold tw; split_ifs
  · exact center_cont z
  · exact continuous_id

variable {z : G.carrier} (hz : ∀ g, z * g = g * z)

include hz in
lemma tw_action {n : ℕ} (t : ZMod n) (V : SConfigG G S) : sActionG G (tw z t V) = sActionG G V := by
  unfold tw; split_ifs
  · unfold sActionG; simp_rw [center_sHol hz]
  · rfl

/-- The weight of one step. -/
@[irreducible] def stp (β : ℝ) (v v' : SConfigG G S) (w : TConfigG G S) : ℝ := Real.exp (-(β * (sActionG G v + tAction v v' w)))

lemma stp_cont : Continuous fun p : (SConfigG G S × SConfigG G S) × TConfigG G S => stp β p.1.1 p.1.2 p.2 := by
  unfold stp
  exact Real.continuous_exp.comp (continuous_const.mul ((sAction_cont.comp (continuous_fst.comp continuous_fst)).add tAction_cont)).neg

/-- One step, integrated over the links in time. -/
lemma step_int (v v' : SConfigG G S) : ∫ w, stp β v v' w ∂(tHaarG G (S := S)) =
    Real.exp (β / 2 * sActionG G v' - β / 2 * sActionG G v) * kernel β v v' := by
  unfold kernel stp
  have e : ∀ w, Real.exp (-(β * (sActionG G v + tAction v v' w))) = Real.exp (-β * sActionG G v) * Real.exp (-β * tAction v v' w) := fun w => by rw [← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_const_mul, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

section Cyclic
variable {n : ℕ} [NeZero n]

/-- The twisted weight of the slices. -/
@[irreducible] def wt2 (β : ℝ) (z : G.carrier) (q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S)) : ℝ :=
  ∏ t, stp β (q.1 t) (tw z t (q.1 (t + 1))) (q.2 t)

lemma wt2_cont (z : G.carrier) : Continuous (wt2 (n := n) (S := S) β z) := by
  unfold wt2
  refine continuous_finsetProd _ fun t _ => ?_
  have a : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => q.1 t := (continuous_apply t).comp continuous_fst
  have b : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => q.1 (t + 1) := (continuous_apply (t + 1)).comp continuous_fst
  have c : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => q.2 t := (continuous_apply t).comp continuous_snd
  have e : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => tw z t (q.1 (t + 1)) := (tw_cont z t).comp b
  have k : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => ((q.1 t, tw z t (q.1 (t + 1))), q.2 t) := (a.prodMk e).prodMk c
  exact stp_cont.comp k

include hz in
lemma fluxW_slices (U : GaugeConfig G (RTorus n S)) : fluxW β (at' z corner) U = wt2 β z (slicesG G U) := by
  unfold fluxW wt2 stp
  rw [flux_slices hz, ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]; rfl

include hz in
lemma wt2_int (V : ZMod n → SConfigG G S) : ∫ W, wt2 β z (V, W) ∂(Measure.pi fun _ : ZMod n => tHaarG G (S := S)) = ∏ t, kernel β (V t) (tw z t (V (t + 1))) := by
  unfold wt2
  rw [integral_fintype_prod_eq_prod (fun (t : ZMod n) w => stp β (V t) (tw z t (V (t + 1))) w)]
  simp_rw [step_int, tw_action hz]
  have e : ∑ t : ZMod n, β / 2 * sActionG G (V (t + 1)) = ∑ t, β / 2 * sActionG G (V t) := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun t => β / 2 * sActionG G (V t)
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib, e, sub_self, Real.exp_zero, one_mul]

include hz in
lemma flux_cyclic : fluxZ β (at' z (corner (n := n) (S := S))) = ∫ V, ∏ t : ZMod n, kernel β (V t) (tw z t (V (t + 1))) ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) := by
  have h := integral_map (μ := haarConfigG G (Site := RTorus n S)) measurable_slices.aemeasurable (wt2_cont (β := β) z).measurable.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  unfold fluxZ
  simp_rw [fluxW_slices hz]
  rw [← h, integral_prod _ (int_cont _ (wt2_cont z))]
  simp_rw [wt2_int hz]
end Cyclic

lemma tw_cast (m : ℕ) (i : Fin m) (V : SConfigG G S) : tw (n := m + 1) z i.castSucc V = V := by
  have a : (i.castSucc : Fin (m + 1)) + 1 = i.succ := Fin.coeSucc_eq_succ
  unfold tw
  refine if_neg fun e => Fin.succ_ne_zero i ?_
  rw [← a]
  exact add_eq_zero_iff_eq_neg.2 e

lemma tw_last (m : ℕ) (V : SConfigG G S) : tw (n := m + 1) z (Fin.last m) V = center 0 z V := by
  unfold tw
  exact if_pos (eq_neg_of_add_eq_zero_left (Fin.last_add_one m))

/-- The cyclic product with the twist is an open path. -/
lemma cyc (m : ℕ) (V : Fin (m + 1) → SConfigG G S) : ∏ t : Fin (m + 1), kernel β (V t) (tw (n := m + 1) z t (V (t + 1))) =
    chain β m (fun _ _ => 1) (V 0) (Fin.tail V) (center 0 z (V 0)) := by
  have h := chain_open_eq β m (fun _ _ => 1) V (center 0 z (V 0))
  simp only [one_mul] at h
  rw [show (fun _ _ => 1 : Fin m → SConfigG G S → ℝ) = Fin.tail (fun _ _ => 1 : Fin (m + 1) → SConfigG G S → ℝ) from rfl, ← h]
  refine (Fin.prod_univ_castSucc _).trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_)
  · rw [tw_cast, Fin.coeSucc_eq_succ]
  · rw [tw_last, Fin.last_add_one]

include hz in
/-- **The twisted box is the trace of the kernel with the center symmetry.** -/
theorem flux_trace (hβ : 0 ≤ β) (m : ℕ) : fluxZ β (at' z (corner (n := m + 1) (S := S))) = ∫ x, kpowG G β m (x, center 0 z x) ∂(sHaarG G (S := S)) := by
  rw [flux_cyclic hz]
  refine (integral_congr_ae (Eventually.of_forall fun V => cyc m V)).trans ?_
  refine (integral_fin_cons (G := G) (S := S) (fun V => chain β m (fun _ _ => 1) (V 0) (Fin.tail V) (center 0 z (V 0)))).trans ?_
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hp : Measurable fun p : SConfigG G S × (Fin m → SConfigG G S) => (p.1, p.2, center 0 z p.1) := measurable_fst.prodMk (measurable_snd.prodMk ((center_cont z).measurable.comp measurable_fst))
  have me : Measurable fun p : SConfigG G S × (Fin m → SConfigG G S) => chain β m (fun _ _ => 1) p.1 p.2 (center 0 z p.1) :=
    (measurable_chain (G := G) (S := S) β m (fun _ _ => 1) fun _ => measurable_const).comp hp
  rw [integral_prod _ (Integrable.of_bound me.aestronglyMeasurable (1 ^ m) (Eventually.of_forall fun p => abs_chain_le hβ zero_le_one m _ (fun _ _ => by simp) p.1 p.2 _))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (integral_chain hβ zero_le_one m (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => by simp) x (center 0 z x)).trans (wk_one β m _ _)

end YMGap.Loop
end
#print axioms YMGap.Loop.flux_trace

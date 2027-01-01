import YMGap.Across
import YMGap.Surface

/-! # The twisted box sliced across the plane of the twist

Take one of the sides across the plane as the time. Then the twist sits in each slice at the same place. It is a positive weight on the slices, so the twisted box has a spectrum in this direction too. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Center YMGap.Flux YMGap.Loop YMGap.BoxAvg YMGap.Across YMGap.Surface
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Side

variable {d : ℕ} {G : UGroup d} {β : ℝ} {z : G.carrier}

/-- The plane of the second and the third direction. -/
def side (μ ν : Fin 4) : Prop := (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)

instance (μ ν : Fin 4) : Decidable (side μ ν) := by unfold side; infer_instance

/-- The twist on that plane. -/
def sd {X : Type} (z : G.carrier) (P : X → Prop) [DecidablePred P] (x : X) (μ ν : Fin 4) : G.carrier := if P x ∧ side μ ν then z else 1

lemma sd_twist {X : Type} (hz : ∀ g, z * g = g * z) (z2 : z * z = 1) (P : X → Prop) [DecidablePred P] : Twist (sd z P) where
  symm x μ ν := by
    have : side μ ν ↔ side ν μ := by unfold side; tauto
    unfold sd; simp only [this]
  central x μ ν g := by unfold sd; split_ifs; exacts [hz g, by rw [one_mul, mul_one]]
  two x μ ν := by unfold sd; split_ifs; exacts [z2, one_mul 1]

section Slices
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {n : ℕ} [NeZero n]

/-- The corners in a slice. -/
def cs (y : SSite S) : Prop := y 0 = -1 ∧ y 1 = -1

instance : DecidablePred (cs (S := S)) := fun y => by unfold cs; infer_instance

/-- The action of a slice with the twist. -/
def sz (z : G.carrier) (V : SConfigG G S) : ℝ := ∑ q : SPlaq S, (1 - reTrG G ((if cs q.1 ∧ side q.2.1.1.succ q.2.1.2.succ then z else 1) * sHol V q) / (d : ℝ))

lemma sz_cont : Continuous (sz (S := S) z) := by
  unfold sz sHol
  exact continuous_finsetSum _ fun q _ => continuous_const.sub ((continuous_reTr.comp (continuous_const.mul (by fun_prop))).div_const _)

/-- The weight of a slice. -/
def sw (β : ℝ) (z : G.carrier) : C(SConfigG G S, ℝ) := ⟨fun V => Real.exp (-(β / 2 * (sz z V - sActionG G V))), Real.continuous_exp.comp (continuous_const.mul (sz_cont.sub sAction_cont)).neg⟩

lemma sw_pos (V : SConfigG G S) : 0 < sw β z V := Real.exp_pos _

lemma side_slices (U : GaugeConfig G (RTorus n S)) :
    ∑ p : Plaquette (RTorus n S), term (sd z fun x : RTorus n S => cs x.2) U p.site p.dir1 p.dir2 = ∑ t, (sz z (sliceV U t) + tAction (sliceV U t) (sliceV U (t + 1)) (sliceW U t)) := by
  rw [← (plaqSplit (n := n) (S := S)).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sz tAction
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) (Finset.sum_congr rfl fun e _ => ?_)
  · obtain ⟨y, ⟨⟨k, l⟩, hkl⟩⟩ := q
    show term (sd z fun x : RTorus n S => cs x.2) U (site t y) k.succ l.succ = _
    simp only
    rw [← hol_site_spatial U t y hkl]; rfl
  · obtain ⟨y, k⟩ := e
    show term (sd z fun x : RTorus n S => cs x.2) U (site t y) 0 k.succ = tTerm (sliceV U t) (sliceV U (t + 1)) (sliceW U t) (y, k)
    have h : ¬ (cs (site t y).2 ∧ side 0 k.succ) := fun h => h.2.elim (fun a => absurd a.1 (by decide)) fun a => absurd a.1 (by decide)
    unfold term sd tTerm
    rw [if_neg h, one_mul, ← hol_site_temporal U t y k]; rfl

/-- The weight of the slices. -/
@[irreducible] def wt3 (β : ℝ) (z : G.carrier) (q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S)) : ℝ := ∏ t, (sw β z (q.1 t) ^ 2 * stp β (q.1 t) (q.1 (t + 1)) (q.2 t))

lemma wt3_cont : Continuous (wt3 (n := n) (S := S) β z) := by
  unfold wt3
  refine continuous_finsetProd _ fun t _ => ?_
  have a : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => q.1 t := (continuous_apply t).comp continuous_fst
  have b : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => q.1 (t + 1) := (continuous_apply (t + 1)).comp continuous_fst
  have c : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => q.2 t := (continuous_apply t).comp continuous_snd
  have k : Continuous fun q : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => ((q.1 t, q.1 (t + 1)), q.2 t) := (a.prodMk b).prodMk c
  exact (((sw β z).continuous.comp a).pow 2).mul (stp_cont.comp k)

lemma side_weight (U : GaugeConfig G (RTorus n S)) : fluxW β (sd z fun x : RTorus n S => cs x.2) U = wt3 β z (slicesG G U) := by
  have e : ∀ v v' w, sw (S := S) β z v ^ 2 * stp β v v' w = Real.exp (-(β * (sz z v + tAction v v' w))) := fun v v' w => by
    unfold stp
    show Real.exp _ ^ 2 * _ = _
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  unfold fluxW wt3
  simp_rw [e]
  rw [side_slices, ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]; rfl

lemma wt3_int (V : ZMod n → SConfigG G S) : ∫ W, wt3 β z (V, W) ∂(Measure.pi fun _ : ZMod n => tHaarG G (S := S)) = ∏ t, (sw β z (V t) ^ 2 * kernel β (V t) (V (t + 1))) := by
  unfold wt3
  rw [integral_fintype_prod_eq_prod (fun (t : ZMod n) w => sw β z (V t) ^ 2 * stp β (V t) (V (t + 1)) w)]
  simp_rw [integral_const_mul, step_int]
  have e : ∑ t : ZMod n, β / 2 * sActionG G (V (t + 1)) = ∑ t, β / 2 * sActionG G (V t) := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun t => β / 2 * sActionG G (V t)
  have f : ∏ t : ZMod n, Real.exp (β / 2 * sActionG G (V (t + 1)) - β / 2 * sActionG G (V t)) = 1 := by
    rw [← Real.exp_sum, Finset.sum_sub_distrib, e, sub_self, Real.exp_zero]
  simp_rw [Finset.prod_mul_distrib]
  rw [f, one_mul]

lemma side_cyclic : fluxZ β (sd z fun x : RTorus n S => cs x.2) = ∫ V, ∏ t : ZMod n, (sw β z (V t) ^ 2 * kernel β (V t) (V (t + 1))) ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) := by
  have h := integral_map (μ := haarConfigG G (Site := RTorus n S)) measurable_slices.aemeasurable (wt3_cont (β := β) (z := z)).measurable.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  unfold fluxZ
  simp_rw [side_weight]
  rw [← h, integral_prod _ (int_cont _ wt3_cont)]
  simp_rw [wt3_int]

/-- **The trace formula across the plane.** -/
theorem side_trace (hβ : 0 ≤ β) (m : ℕ) : fluxZ β (sd z fun x : RTorus (m + 1) S => cs x.2) = ∫ a, kit (kw (sw β z) β) m (a, a) ∂(sHaarG G (S := S)) := by
  rw [side_cyclic]
  obtain ⟨C, hC⟩ := (isCompact_range ((sw (S := S) β z).continuous.pow 2)).isBounded.exists_norm_le
  have h := integral_cyclic_fin (G := G) (S := S) hβ m (fun _ V => sw β z V ^ 2) (fun _ => ((sw β z).continuous.pow 2).measurable) (C := C)
    ((norm_nonneg _).trans (hC _ ⟨fun _ => 1, rfl⟩)) fun _ V => hC _ ⟨V, rfl⟩
  refine Eq.trans h (integral_congr_ae (Eventually.of_forall fun a => ?_))
  simp only
  rw [kit_wk _ hβ, show (Fin.tail fun (_ : Fin (m + 1)) (V : SConfigG G S) => sw β z V ^ 2) = fun _ V => sw β z V ^ 2 from rfl]
  ring
end Slices

/-- The twisted box with the plane in the second and third place. -/
def twS (β : ℝ) (z : G.carrier) (N : Fin 4 → ℕ) : ℝ :=
  if h : ∀ μ, 0 < N μ then
    haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    fluxZ (X := QTorus N) β (sd z fun x => x 1 = -1 ∧ x 2 = -1)
  else 1

/-- The relabelling of the axes. -/
def rot : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2

lemma plane_rot : ∀ μ ν : Fin 4, plane μ ν ↔ side (rot.symm μ) (rot.symm ν) := by unfold plane side rot; decide

variable (hz : ∀ g, z * g = g * z) (z2 : z * z = 1)

include hz z2 in
lemma twZ_rot (N : Fin 4 → ℕ) : twZ β z N = twS β z (N ∘ rot) := by
  by_cases h : ∀ μ, 0 < N μ
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    have h' : ∀ μ, 0 < (N ∘ rot) μ := fun μ => h _
    haveI : ∀ μ, NeZero ((N ∘ rot) μ) := fun μ => ⟨(h _).ne'⟩
    rw [twZ_eq, twS, dif_pos h']
    refine flux_iso (at_twist hz z2 _) (sd_twist hz z2 _) (qperm N rot) rot.symm (qperm_shift N _) (fun x μ ν => ?_) β
    unfold at' sd
    exact if_congr (and_congr Iff.rfl (plane_rot μ ν)) rfl rfl
  · rw [twZ, twS, dif_neg h, dif_neg fun h' => h fun μ => by simpa using h' (rot.symm μ)]

include hz z2 in
lemma twS_slices (n : ℕ) [NeZero n] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] : twS β z (Fin.cons n S : Fin 4 → ℕ) = fluxZ β (sd z fun x : RTorus n S => cs x.2) := by
  have h : ∀ μ, 0 < (Fin.cons n S : Fin 4 → ℕ) μ := fun μ => Nat.pos_of_ne_zero (NeZero.ne _)
  rw [twS, dif_pos h]
  exact (flux_iso (sd_twist hz z2 _) (sd_twist hz z2 _) (rq n S) (Equiv.refl _) rq_shift (fun x μ ν => rfl) β).symm

include hz z2 in
/-- **The twisted box has a spectrum across the plane.** -/
theorem spec_across (hβ : 0 ≤ β) {t r d' : ℕ} (ht : 2 ≤ t) (hr : 2 ≤ r) (hd : 2 ≤ d') : Syl.Spec fun c => twZ β z ![t, r, c, d'] := by
  haveI := sides ht hr hd
  obtain ⟨ι, μ, j, h0, h1, h2, h3⟩ := weighted (S := ![t, r, d']) (sw β z) hβ sw_pos
  refine ⟨ι, μ, j, h0, h1, h2, fun c hc => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 + 1 := ⟨c - 2, by omega⟩
  have e : (![t, r, m + 1 + 1, d'] : Fin 4 → ℕ) ∘ rot = Fin.cons (m + 1 + 1) ![t, r, d'] := by funext μ; fin_cases μ <;> rfl
  show HasSum _ (twZ β z ![t, r, m + 1 + 1, d'])
  rw [twZ_rot hz z2, e, twS_slices hz z2, side_trace hβ]
  exact h3 m

include hz z2 in
/-- The two sides across the plane can be exchanged. -/
lemma twZ_cross (t r c d' : ℕ) : twZ β z ![t, r, c, d'] = twZ β z ![t, r, d', c] := by
  have e : (![t, r, d', c] : Fin 4 → ℕ) = ![t, r, c, d'] ∘ Equiv.swap 2 3 := by funext μ; fin_cases μ <;> rfl
  rw [e]
  generalize (![t, r, c, d'] : Fin 4 → ℕ) = N
  by_cases h : ∀ μ, 0 < N μ
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    haveI : ∀ μ, NeZero ((N ∘ Equiv.swap 2 3) μ) := fun μ => ⟨(h _).ne'⟩
    rw [twZ_eq, twZ_eq]
    refine flux_iso (at_twist hz z2 _) (at_twist hz z2 _) (qperm N (Equiv.swap 2 3)) (Equiv.swap (2 : Fin 4) 3).symm (qperm_shift N _) (fun x μ ν => ?_) β
    unfold at'
    exact if_congr (and_congr Iff.rfl (by revert μ ν; unfold plane; decide)) rfl rfl
  · rw [twZ, twZ, dif_neg h, dif_neg fun h' => h fun μ => by simpa using h' (Equiv.swap 2 3 μ)]

end YMGap.Side
end
#print axioms YMGap.Side.spec_across
#print axioms YMGap.Side.twZ_cross

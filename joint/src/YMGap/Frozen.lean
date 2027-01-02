import YMGap.Layers
import YMGap.SquareUp
import SylWilson

/-! # One block step of the gauge field with the coarse field frozen

The block step `Rule.straight` with side 2 takes the product of two fine links as a coarse link, up to a noise with the price `γ (1 - Re tr v / d)`. Freeze the coarse field at the identity. What is left is an integral over the fine field with the Wilson weight and the weight `exp(-γ (1 - Re tr (U₁ U₂) / d))` on each coarse link.

Cut the fine box at the even times. The kernel from one cut to the next is symmetric, because a reflection in time exchanges the two halves. So by the Two-Layer Theorem the frozen box is a sum of powers of nonnegative numbers in every direction (`symSpec`). Therefore all that is known for the Wilson box holds for it, for every gauge group and every `β ≥ 0` and `γ`: if one box passes, the sizes differ only by an exponentially small amount from there on (`local_step`). That one box passes is a hypothesis. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace YMGap.Frozen
open YMGap.Layers

variable {d : ℕ} {G : UGroup d}

/-- The price of a group element without the factor. -/
def tt (g : G.carrier) : ℝ := 1 - reTrG G g / (d : ℝ)

lemma tt_cont : Continuous (tt (G := G)) := continuous_const.sub (continuous_reTr.div_const _)

lemma tt_inv (g : G.carrier) : tt g⁻¹ = tt g := by unfold tt reTrG; rw [re_trace_inv]

/-! ## The frozen weight on a lattice -/
section Lattice
variable {X : Type} [Lattice4D X] [Fintype X]

/-- The sum over the coarse links. They start at the sites in `P` and consist of two fine links. -/
def pin (P : X → Prop) [DecidablePred P] (U : GaugeConfig G X) : ℝ := ∑ x, ∑ μ : Fin 4, if P x then tt (U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, μ⟩) else 0

lemma pin_cont (P : X → Prop) [DecidablePred P] : Continuous (pin (G := G) P) := by
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => ?_
  split_ifs
  · exact tt_cont.comp ((continuous_apply _).mul (continuous_apply _))
  · exact continuous_const

variable (G) in
/-- The partition function with the coarse field frozen at the identity. -/
def frz (β γ : ℝ) (P : X → Prop) [DecidablePred P] : ℝ := ∫ U, Real.exp (-(γ * pin P U)) * boltz β U ∂(haarConfigG G (Site := X))

variable {Y : Type} [Lattice4D Y] [Fintype Y]

theorem frz_iso {P : X → Prop} [DecidablePred P] {Q : Y → Prop} [DecidablePred Q] (φ : X ≃ Y) (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ)) (hP : ∀ x, P x ↔ Q (φ x)) (β γ : ℝ) : frz G β γ P = frz G β γ Q := by
  have h := (measurePreserving_piCongrLeft (fun _ : Link Y => haarG G) (LSymm.linkMap φ π)).integral_comp' (g := fun V : GaugeConfig G Y => Real.exp (-(γ * pin Q V)) * boltz β V)
  unfold frz haarConfigG
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun U => ?_)) h
  set V := MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (LSymm.linkMap φ π) U with hV
  have e : U = fun ℓ => V (LSymm.linkMap φ π ℓ) := by
    funext ℓ; exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G.carrier) (LSymm.linkMap φ π) U ℓ).symm
  have key : ∀ V : GaugeConfig G Y, Real.exp (-(γ * pin P fun ℓ => V (LSymm.linkMap φ π ℓ))) * boltz β (fun ℓ => V (LSymm.linkMap φ π ℓ)) = Real.exp (-(γ * pin Q V)) * boltz β V := fun V => by
    have a : boltz β (fun ℓ => V (LSymm.linkMap φ π ℓ)) = boltz β V := by
      unfold boltz; rw [LSymm.wilsonAction_iso φ π hφ β]
    have b : pin P (fun ℓ => V (LSymm.linkMap φ π ℓ)) = pin Q V := by
      unfold pin
      rw [← φ.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) (Equiv.sum_comp π fun μ => if Q (φ x) then tt (V ⟨φ x, μ⟩ * V ⟨Lattice4D.shift (φ x) μ, μ⟩) else 0)
      have l : ∀ (y : X) (ν : Fin 4), LSymm.linkMap φ π ⟨y, ν⟩ = ⟨φ y, π ν⟩ := fun _ _ => rfl
      simp only [l, hφ]
      by_cases h : P x
      · rw [if_pos h, if_pos ((hP x).1 h)]
      · rw [if_neg h, if_neg fun q => h ((hP x).2 q)]
    rw [a, b]
  exact (congrArg (fun U : GaugeConfig G X => Real.exp (-(γ * pin P U)) * boltz β U) e).trans (key V)
end Lattice

/-- An even coordinate. -/
def ev {n : ℕ} (z : ZMod n) : Prop := z.val % 2 = 0

instance {n : ℕ} : DecidablePred (ev (n := n)) := fun z => by unfold ev; infer_instance

/-- The sites with four even coordinates. -/
def corners (N : Fin 4 → ℕ) (x : QTorus N) : Prop := ∀ μ, ev (x μ)

instance (N : Fin 4 → ℕ) : DecidablePred (corners N) := fun x => by unfold corners; infer_instance

variable (G) in
/-- The frozen partition function of a box. -/
def Fq (β γ : ℝ) (N : Fin 4 → ℕ) : ℝ :=
  if h : ∀ μ, 0 < N μ then
    haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    frz G β γ (corners N)
  else 1

lemma Fq_eq (β γ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Fq G β γ N = frz G β γ (corners N) := by
  rw [Fq, dif_pos fun μ => Nat.pos_of_ne_zero (NeZero.ne _)]

theorem Fq_perm (β γ : ℝ) (N : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) : Fq G β γ (N ∘ π) = Fq G β γ N := by
  by_cases h : ∀ μ, 0 < N μ
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    haveI : ∀ μ, NeZero ((N ∘ π) μ) := fun μ => ⟨(h (π μ)).ne'⟩
    rw [Fq_eq, Fq_eq]
    exact (frz_iso (qperm N π) π.symm (qperm_shift N π) (fun x => ⟨fun k μ => k (π μ), fun k μ => by obtain ⟨ν, rfl⟩ := π.surjective μ; exact k ν⟩) β γ).symm
  · have h' : ¬ ∀ μ, 0 < (N ∘ π) μ := fun h2 => h fun μ => by have := h2 (π.symm μ); simpa using this
    rw [Fq, Fq, dif_neg h, dif_neg h']

/-! ## Two fine steps in time -/
section Time
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

def sev (y : SSite S) : Prop := ∀ k, ev (y k)

instance : DecidablePred (sev (S := S)) := fun y => by unfold sev; infer_instance

/-- The coarse links inside a cut. -/
def ps (V : SConfigG G S) : ℝ := ∑ y : SSite S, ∑ k : Fin 3, if sev y then tt (V (y, k) * V (sshift y k, k)) else 0

/-- The coarse links from one cut to the next. -/
def pt (W W' : TConfigG G S) : ℝ := ∑ y : SSite S, if sev y then tt (W y * W' y) else 0

lemma ps_cont : Continuous (ps (G := G) (S := S)) := by
  refine continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact tt_cont.comp ((continuous_apply _).mul (continuous_apply _))
  · exact continuous_const

lemma pt_cont : Continuous fun p : TConfigG G S × TConfigG G S => pt p.1 p.2 := by
  refine continuous_finsetSum _ fun y _ => ?_
  split_ifs
  · exact tt_cont.comp (((continuous_apply y).comp continuous_fst).mul ((continuous_apply y).comp continuous_snd))
  · exact continuous_const

lemma pt_flip (W W' : TConfigG G S) : pt (fun y => (W' y)⁻¹) (fun y => (W y)⁻¹) = pt W W' := by
  unfold pt
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_inv_rev, tt_inv]

def rcorners (n : ℕ) (S : Fin 3 → ℕ) (x : RTorus n S) : Prop := ev x.1 ∧ sev x.2

instance (n : ℕ) : DecidablePred (rcorners n S) := fun x => by unfold rcorners; infer_instance

lemma pin_slices {n : ℕ} [NeZero n] (U : GaugeConfig G (RTorus n S)) :
    pin (rcorners n S) U = ∑ t, if ev t then ps (sliceV U t) + pt (sliceW U t) (sliceW U (t + 1)) else 0 := by
  unfold pin
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : ev t
  · rw [if_pos h]
    unfold ps pt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : sev y
    · have r : rcorners n S (t, y) := ⟨h, hy⟩
      simp only [if_pos r, if_pos hy]
      rw [Fin.sum_univ_succ, add_comm]
      rfl
    · have r : ¬ rcorners n S (t, y) := fun q => hy q.2
      simp only [if_neg r, if_neg hy, Finset.sum_const_zero, add_zero]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun μ _ => if_neg fun q : rcorners n S (t, y) => h q.1

variable (β γ : ℝ)

/-- The part of the weight on a cut. -/
def cut (a : SConfigG G S) : ℝ := Real.exp (-(β / 2 * sActionG G a + γ / 2 * ps a))

/-- The weight between two cuts. -/
def mid (a a' b : SConfigG G S) (c e : TConfigG G S) : ℝ := Real.exp (-(β * (tAction a b c + sActionG G b + tAction b a' e) + γ * pt c e))

/-- The kernel from one cut to the next. -/
def lay (p : SConfigG G S × SConfigG G S) : ℝ := cut β γ p.1 * cut β γ p.2 * ∫ b, ∫ c, ∫ e, mid β γ p.1 p.2 b c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) ∂(sHaarG G (S := S))

lemma cut_cont : Continuous (cut (G := G) (S := S) β γ) := Real.continuous_exp.comp ((continuous_const.mul continuous_sAction).add (continuous_const.mul ps_cont)).neg

lemma mid_cont : Continuous fun q : (((SConfigG G S × SConfigG G S) × SConfigG G S) × TConfigG G S) × TConfigG G S => mid β γ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 := by
  have a : Continuous fun q : (((SConfigG G S × SConfigG G S) × SConfigG G S) × TConfigG G S) × TConfigG G S => q.1.1.1.1 := by fun_prop
  have a' : Continuous fun q : (((SConfigG G S × SConfigG G S) × SConfigG G S) × TConfigG G S) × TConfigG G S => q.1.1.1.2 := by fun_prop
  have b : Continuous fun q : (((SConfigG G S × SConfigG G S) × SConfigG G S) × TConfigG G S) × TConfigG G S => q.1.1.2 := by fun_prop
  have c : Continuous fun q : (((SConfigG G S × SConfigG G S) × SConfigG G S) × TConfigG G S) × TConfigG G S => q.1.2 := by fun_prop
  have e : Continuous fun q : (((SConfigG G S × SConfigG G S) × SConfigG G S) × TConfigG G S) × TConfigG G S => q.2 := by fun_prop
  exact Real.continuous_exp.comp ((continuous_const.mul (((continuous_tAction_full.comp ((a.prodMk b).prodMk c)).add (continuous_sAction.comp b)).add
    (continuous_tAction_full.comp ((b.prodMk a').prodMk e)))).add (continuous_const.mul (pt_cont.comp (c.prodMk e)))).neg

attribute [local irreducible] mid cut

lemma mid3 : Continuous fun q : ((SConfigG G S × SConfigG G S) × SConfigG G S) × TConfigG G S => ∫ e, mid β γ q.1.1.1 q.1.1.2 q.1.2 q.2 e ∂(tHaarG G (S := S)) :=
  ip (F := fun q : ((SConfigG G S × SConfigG G S) × SConfigG G S) × TConfigG G S => fun e => mid β γ q.1.1.1 q.1.1.2 q.1.2 q.2 e) (mid_cont β γ)

lemma mid2 : Continuous fun q : (SConfigG G S × SConfigG G S) × SConfigG G S => ∫ c, ∫ e, mid β γ q.1.1 q.1.2 q.2 c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) :=
  ip (F := fun q : (SConfigG G S × SConfigG G S) × SConfigG G S => fun c => ∫ e, mid β γ q.1.1 q.1.2 q.2 c e ∂(tHaarG G (S := S))) (mid3 β γ)

lemma mid1 : Continuous fun q : SConfigG G S × SConfigG G S => ∫ b, ∫ c, ∫ e, mid β γ q.1 q.2 b c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) ∂(sHaarG G (S := S)) :=
  ip (F := fun q : SConfigG G S × SConfigG G S => fun b => ∫ c, ∫ e, mid β γ q.1 q.2 b c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S))) (mid2 β γ)

lemma lay_cont : Continuous (lay (G := G) (S := S) β γ) := (((cut_cont β γ).comp continuous_fst).mul ((cut_cont β γ).comp continuous_snd)).mul (mid1 β γ)

lemma lay_pos (p : SConfigG G S × SConfigG G S) : 0 < lay β γ p := by
  refine mul_pos (mul_pos ?_ ?_) ?_
  · unfold cut; exact Real.exp_pos _
  · unfold cut; exact Real.exp_pos _
  have h2 : Continuous fun b : SConfigG G S => ∫ c, ∫ e, mid β γ p.1 p.2 b c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) := (mid2 β γ).comp (f := fun b => (p, b)) (by fun_prop)
  refine pos_int h2 fun b => ?_
  have h3 : Continuous fun c : TConfigG G S => ∫ e, mid β γ p.1 p.2 b c e ∂(tHaarG G (S := S)) := (mid3 β γ).comp (f := fun c => ((p, b), c)) (by fun_prop)
  refine pos_int h3 fun c => ?_
  have h4 : Continuous fun e : TConfigG G S => mid β γ p.1 p.2 b c e := (mid_cont β γ).comp (f := fun e => (((p, b), c), e)) (by fun_prop)
  exact pos_int h4 fun e => by unfold mid; exact Real.exp_pos _

lemma inv_int {f : TConfigG G S → ℝ} (hf : Continuous f) : ∫ W, f (fun y => (W y)⁻¹) ∂(tHaarG G (S := S)) = ∫ W, f W ∂(tHaarG G (S := S)) := by
  have hm : Measurable (fun W y => (W y)⁻¹ : TConfigG G S → TConfigG G S) := measurable_pi_lambda _ fun y => (measurable_pi_apply y).inv
  have h := integral_map (μ := tHaarG G (S := S)) hm.aemeasurable hf.aestronglyMeasurable
  rw [tHaar_map_inv] at h
  exact h.symm

/-- **The reflection.** The kernel from one cut to the next is symmetric. -/
theorem lay_symm (a a' : SConfigG G S) : lay β γ (a, a') = lay β γ (a', a) := by
  have inv_cont : Continuous fun W : TConfigG G S => (fun y => (W y)⁻¹ : TConfigG G S) := continuous_pi fun y => (continuous_apply y).inv
  have k : ∀ b : SConfigG G S, ∫ c, ∫ e, mid β γ a a' b c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) = ∫ c, ∫ e, mid β γ a' a b c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) := fun b => by
    have c2 : ∀ x x' : SConfigG G S, Continuous fun q : TConfigG G S × TConfigG G S => mid β γ x x' b q.1 q.2 := fun x x' =>
      (mid_cont β γ).comp (f := fun q : TConfigG G S × TConfigG G S => ((((x, x'), b), q.1), q.2)) (by fun_prop)
    have f : ∀ c e : TConfigG G S, mid β γ a a' b (fun y => (e y)⁻¹) (fun y => (c y)⁻¹) = mid β γ a' a b c e := fun c e => by
      unfold mid
      rw [pt_flip]
      simp only [tAction, tTerm_inv]
      congr 3; ring
    have c3 : Continuous fun c : TConfigG G S => ∫ e, mid β γ a a' b c e ∂(tHaarG G (S := S)) := (mid3 β γ).comp (f := fun c => (((a, a'), b), c)) (by fun_prop)
    have c4 : ∀ c : TConfigG G S, Continuous fun e : TConfigG G S => mid β γ a a' b c e := fun c => (c2 a a').comp (f := fun e => (c, e)) (by fun_prop)
    have c5 : Continuous (Function.uncurry fun c e : TConfigG G S => mid β γ a a' b (fun y => (c y)⁻¹) (fun y => (e y)⁻¹)) :=
      (c2 a a').comp (f := fun q : TConfigG G S × TConfigG G S => ((fun y => (q.1 y)⁻¹ : TConfigG G S), (fun y => (q.2 y)⁻¹ : TConfigG G S))) ((inv_cont.comp continuous_fst).prodMk (inv_cont.comp continuous_snd))
    have i1 : ∫ c, ∫ e, mid β γ a a' b c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) = ∫ c, ∫ e, mid β γ a a' b (fun y => (c y)⁻¹) (fun y => (e y)⁻¹) ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) :=
      (inv_int c3).symm.trans (integral_congr_ae (Eventually.of_forall fun c => (inv_int (c4 fun y => (c y)⁻¹)).symm))
    rw [i1, integral_integral_swap (ci c5)]
    simp only [f]
  unfold lay
  simp only [k]
  ring

/-! ### Pairs of times -/
section Pair
variable (m : ℕ) [NeZero m]

instance pair_ne : NeZero (m * 2) := ⟨Nat.mul_ne_zero (NeZero.ne m) two_ne_zero⟩

def e0 (i : ZMod m) : ZMod (m * 2) := ((i.val * 2 : ℕ) : ZMod (m * 2))
def e1 (i : ZMod m) : ZMod (m * 2) := ((i.val * 2 + 1 : ℕ) : ZMod (m * 2))

lemma e0_val (i : ZMod m) : (e0 m i).val = i.val * 2 := ZMod.val_cast_of_lt (by have := ZMod.val_lt i; omega)
lemma e1_val (i : ZMod m) : (e1 m i).val = i.val * 2 + 1 := ZMod.val_cast_of_lt (by have := ZMod.val_lt i; omega)
lemma ev0 (i : ZMod m) : ev (e0 m i) := by unfold ev; rw [e0_val]; omega
lemma ev1 (i : ZMod m) : ¬ ev (e1 m i) := by unfold ev; rw [e1_val]; omega
lemma s0 (i : ZMod m) : e0 m i + 1 = e1 m i := by unfold e0 e1; push_cast; ring

lemma s1 (i : ZMod m) : e1 m i + 1 = e0 m (i + 1) := by
  have b : ((i + 1).val : ZMod m) = ((i.val + 1 : ℕ) : ZMod m) := by rw [ZMod.natCast_zmod_val]; push_cast; rw [ZMod.natCast_zmod_val]
  have k := (ZMod.natCast_eq_natCast_iff _ _ _).2 (((ZMod.natCast_eq_natCast_iff _ _ _).1 b).mul_right' 2)
  unfold e0 e1
  rw [k]; push_cast; ring

/-- The times are the even ones and the odd ones. -/
def both : ZMod m ⊕ ZMod m ≃ ZMod (m * 2) := Equiv.ofBijective (Sum.elim (e0 m) (e1 m)) (by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_sum, ZMod.card, ZMod.card]; ring⟩
  rintro (i | i) (j | j) h <;> have h' := congrArg ZMod.val h <;> simp only [Sum.elim_inl, Sum.elim_inr, e0_val, e1_val] at h'
  · exact congrArg Sum.inl (ZMod.val_injective m (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (ZMod.val_injective m (by omega)))

lemma sum_both (f : ZMod (m * 2) → ℝ) : ∑ t, f t = ∑ i, (f (e0 m i) + f (e1 m i)) := by
  rw [← (both m).sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl

/-- The fields at the even times and those at the odd times. -/
def unzip {E : Type*} (V : ZMod (m * 2) → E) : (ZMod m → E) × (ZMod m → E) := (fun i => V (e0 m i), fun i => V (e1 m i))

lemma unzip_mp {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (unzip m (E := E)) (Measure.pi fun _ => ν) ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : ZMod m ⊕ ZMod m => ν) (both m).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : ZMod m ⊕ ZMod m => ν)
  have h := h2.comp h1
  have e : unzip m (E := E) = (MeasurableEquiv.sumPiEquivProdPi fun _ : ZMod m ⊕ ZMod m => E) ∘ (MeasurableEquiv.piCongrLeft (fun _ : ZMod m ⊕ ZMod m => E) (both m).symm) := by
    funext V
    have r : ∀ s : ZMod m ⊕ ZMod m, MeasurableEquiv.piCongrLeft (fun _ : ZMod m ⊕ ZMod m => E) (both m).symm V s = V (both m s) := fun s => by
      conv_lhs => rw [← (both m).symm_apply_apply s]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ZMod m ⊕ ZMod m => E) (both m).symm V (both m s)
    exact Prod.ext (funext fun i => (r (Sum.inl i)).symm) (funext fun i => (r (Sum.inr i)).symm)
  rw [e]; exact h

/-- The weight of the whole box, by even and odd times. -/
def zipped (v : (ZMod m → SConfigG G S) × (ZMod m → SConfigG G S)) (w : (ZMod m → TConfigG G S) × (ZMod m → TConfigG G S)) : ℝ :=
  (∏ i, cut β γ (v.1 i) * cut β γ (v.1 (i + 1))) * ∏ i, mid β γ (v.1 i) (v.1 (i + 1)) (v.2 i) (w.1 i) (w.2 i)

lemma zip_eq (U : GaugeConfig G (RTorus (m * 2) S)) :
    Real.exp (-(γ * pin (rcorners (m * 2) S) U)) * boltz β U = zipped β γ m (unzip m (slicesG G U).1) (unzip m (slicesG G U).2) := by
  rw [boltz_eq_sliceWeight, pin_slices]
  set V := (slicesG G U).1
  set T := (slicesG G U).2
  show Real.exp (-(γ * ∑ t, if ev t then ps (V t) + pt (T t) (T (t + 1)) else 0)) * Real.exp (-(β * ∑ t, (sActionG G (V t) + tAction (V t) (V (t + 1)) (T t)))) = _
  have h : ∏ i : ZMod m, cut β γ (V (e0 m i)) * cut β γ (V (e0 m (i + 1))) = ∏ i : ZMod m, Real.exp (-(β * sActionG G (V (e0 m i)) + γ * ps (V (e0 m i)))) := by
    have r : ∏ i : ZMod m, cut β γ (V (e0 m (i + 1))) = ∏ i : ZMod m, cut β γ (V (e0 m i)) := Equiv.prod_comp (Equiv.addRight (1 : ZMod m)) (fun i => cut β γ (V (e0 m i)))
    rw [Finset.prod_mul_distrib, r, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold cut; rw [← Real.exp_add]; congr 1; ring
  unfold zipped unzip
  simp only
  rw [h, ← Finset.prod_mul_distrib, sum_both, sum_both, ← Real.exp_add]
  simp only [mid, ← Real.exp_add]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (ev0 m i), if_neg (ev1 m i), s0, s1]
  ring

lemma zipped_cont : Continuous fun q : ((ZMod m → SConfigG G S) × (ZMod m → SConfigG G S)) × ((ZMod m → TConfigG G S) × (ZMod m → TConfigG G S)) => zipped β γ m q.1 q.2 := by
  have a : ∀ i : ZMod m, Continuous fun q : ((ZMod m → SConfigG G S) × (ZMod m → SConfigG G S)) × ((ZMod m → TConfigG G S) × (ZMod m → TConfigG G S)) => q.1.1 i := fun i => (continuous_apply i).comp (continuous_fst.comp continuous_fst)
  have b : ∀ i : ZMod m, Continuous fun q : ((ZMod m → SConfigG G S) × (ZMod m → SConfigG G S)) × ((ZMod m → TConfigG G S) × (ZMod m → TConfigG G S)) => q.1.2 i := fun i => (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have c : ∀ i : ZMod m, Continuous fun q : ((ZMod m → SConfigG G S) × (ZMod m → SConfigG G S)) × ((ZMod m → TConfigG G S) × (ZMod m → TConfigG G S)) => q.2.1 i := fun i => (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have e : ∀ i : ZMod m, Continuous fun q : ((ZMod m → SConfigG G S) × (ZMod m → SConfigG G S)) × ((ZMod m → TConfigG G S) × (ZMod m → TConfigG G S)) => q.2.2 i := fun i => (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) (continuous_finsetProd _ fun i _ => ?_)
  · exact ((cut_cont β γ).comp (a i)).mul ((cut_cont β γ).comp (a (i + 1)))
  · exact (mid_cont β γ).comp (f := fun q : ((ZMod m → SConfigG G S) × (ZMod m → SConfigG G S)) × ((ZMod m → TConfigG G S) × (ZMod m → TConfigG G S)) => ((((q.1.1 i, q.1.1 (i + 1)), q.1.2 i), q.2.1 i), q.2.2 i))
      ((((a i).prodMk (a (i + 1))).prodMk (b i)).prodMk (c i) |>.prodMk (e i))

instance osS : OpensMeasurableSpace ((ZMod m → SConfigG G S) × (ZMod m → SConfigG G S)) := by
  haveI : SecondCountableTopology (ZMod m → SConfigG G S) := inferInstance
  haveI : OpensMeasurableSpace (ZMod m → SConfigG G S) := inferInstance
  exact Prod.opensMeasurableSpace

instance osT : OpensMeasurableSpace ((ZMod m → TConfigG G S) × (ZMod m → TConfigG G S)) := by
  haveI : SecondCountableTopology (ZMod m → TConfigG G S) := inferInstance
  haveI : OpensMeasurableSpace (ZMod m → TConfigG G S) := inferInstance
  exact Prod.opensMeasurableSpace

instance osA : OpensMeasurableSpace (((ZMod m → SConfigG G S) × (ZMod m → SConfigG G S)) × ((ZMod m → TConfigG G S) × (ZMod m → TConfigG G S))) := by
  haveI : SecondCountableTopology (ZMod m → SConfigG G S) := inferInstance
  haveI : SecondCountableTopology (ZMod m → TConfigG G S) := inferInstance
  exact Prod.opensMeasurableSpace

/-- **The frozen box is a closed chain of layers.** -/
theorem frozen_cyclic : frz G β γ (rcorners (m * 2) S) = ∫ A, ∏ i : ZMod m, lay β γ (A i, A (i + 1)) ∂(Measure.pi fun _ : ZMod m => sHaarG G (S := S)) := by
  have zc := zipped_cont (G := G) (S := S) β γ m
  have mpV := unzip_mp m (sHaarG G (S := S))
  have mpT := unzip_mp m (tHaarG G (S := S))
  have mp := (mpV.prod mpT)
  have msl : Measurable (slicesG G (n := m * 2) (S := S)) := measurable_slices
  have e1 : frz G β γ (rcorners (m * 2) S) = ∫ q, zipped β γ m q.1 q.2 ∂(((Measure.pi fun _ => sHaarG G (S := S)).prod (Measure.pi fun _ => sHaarG G (S := S))).prod ((Measure.pi fun _ => tHaarG G (S := S)).prod (Measure.pi fun _ => tHaarG G (S := S)))) := by
    have zm : Measurable fun x : (ZMod (m * 2) → SConfigG G S) × (ZMod (m * 2) → TConfigG G S) => zipped β γ m (Prod.map (unzip m) (unzip m) x).1 (Prod.map (unzip m) (unzip m) x).2 := zc.measurable.comp mp.measurable
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable zc.aestronglyMeasurable, ← haarConfig_map_slices,
      integral_map msl.aemeasurable zm.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun U => zip_eq β γ m U)
  rw [e1, integral_prod _ (ci zc)]
  have c1 : Continuous fun v : (ZMod m → SConfigG G S) × (ZMod m → SConfigG G S) => ∫ w, zipped β γ m v w ∂((Measure.pi fun _ => tHaarG G (S := S)).prod (Measure.pi fun _ => tHaarG G (S := S))) := ip (F := fun v w => zipped β γ m v w) zc
  rw [integral_prod _ (ci c1)]
  refine integral_congr_ae (Eventually.of_forall fun A => ?_)
  have inner : ∀ B : ZMod m → SConfigG G S, ∫ w, zipped β γ m (A, B) w ∂((Measure.pi fun _ => tHaarG G (S := S)).prod (Measure.pi fun _ => tHaarG G (S := S))) =
      (∏ i, cut β γ (A i) * cut β γ (A (i + 1))) * ∏ i, ∫ c, ∫ e, mid β γ (A i) (A (i + 1)) (B i) c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) := fun B => by
    have zb : Continuous fun w : (ZMod m → TConfigG G S) × (ZMod m → TConfigG G S) => zipped β γ m (A, B) w := zc.comp (f := fun w => ((A, B), w)) (by fun_prop)
    rw [integral_prod _ (ci zb)]
    unfold zipped
    simp only [integral_const_mul]
    congr 1
    have i3 : ∀ C : ZMod m → TConfigG G S, ∫ D, ∏ i, mid β γ (A i) (A (i + 1)) (B i) (C i) (D i) ∂(Measure.pi fun _ : ZMod m => tHaarG G (S := S)) = ∏ i, ∫ e, mid β γ (A i) (A (i + 1)) (B i) (C i) e ∂(tHaarG G (S := S)) := fun C =>
      integral_fintype_prod_eq_prod (fun i e => mid β γ (A i) (A (i + 1)) (B i) (C i) e)
    simp only [i3]
    exact integral_fintype_prod_eq_prod (fun i c => ∫ e, mid β γ (A i) (A (i + 1)) (B i) c e ∂(tHaarG G (S := S)))
  simp only [inner, integral_const_mul]
  have i2 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ZMod m => sHaarG G (S := S)) (fun (i : ZMod m) b => ∫ c, ∫ e, mid β γ (A i) (A (i + 1)) b c e ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)))
  rw [i2, ← Finset.prod_mul_distrib]
  rfl
end Pair
end Time

/-! ## The box with a frozen coarse field -/

variable (G) in
/-- The frozen partition function by sides. One unit is four fine links, that is two coarse links. -/
def Zf (β γ : ℝ) (a b c e : ℕ) : ℝ := Fq G β γ ![a * 2 * 2, b * 2 * 2, c * 2 * 2, e * 2 * 2]

/-- The spectral form in time. -/
theorem spec_time (β γ : ℝ) {b c e : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (he : 2 ≤ e) : Syl.Spec fun t => Zf G β γ t b c e := by
  haveI : ∀ k, NeZero ((![b * 2 * 2, c * 2 * 2, e * 2 * 2] : Fin 3 → ℕ) k) := fun k => by
    fin_cases k
    · exact ⟨by simp; omega⟩
    · exact ⟨by simp; omega⟩
    · exact ⟨by simp; omega⟩
  obtain ⟨ι, μ, j, h0, h1, h2, h3⟩ := squares (lay_cont (G := G) (S := ![b * 2 * 2, c * 2 * 2, e * 2 * 2]) β γ) (lay_symm β γ) (lay_pos β γ)
  refine ⟨ι, μ, j, h0, h1, h2, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  have k := h3 m
  rw [← cyclic (lay_cont β γ) (2 * m + 3)] at k
  have q := frozen_cyclic (G := G) (S := ![b * 2 * 2, c * 2 * 2, e * 2 * 2]) β γ (2 * m + 3 + 1)
  have z : Zf G β γ (m + 2) b c e = frz G β γ (rcorners ((2 * m + 3 + 1) * 2) ![b * 2 * 2, c * 2 * 2, e * 2 * 2]) := by
    have v : (![(m + 2) * 2 * 2, b * 2 * 2, c * 2 * 2, e * 2 * 2] : Fin 4 → ℕ) = Fin.cons ((2 * m + 3 + 1) * 2) ![b * 2 * 2, c * 2 * 2, e * 2 * 2] := by
      rw [show (m + 2) * 2 * 2 = (2 * m + 3 + 1) * 2 by ring]; rfl
    unfold Zf
    rw [v, Fq_eq]
    refine (frz_iso (rq ((2 * m + 3 + 1) * 2) ![b * 2 * 2, c * 2 * 2, e * 2 * 2]) (Equiv.refl _) rq_shift (fun x => ⟨fun h μ => Fin.cases h.1 (fun k => h.2 k) μ, fun h => ⟨h 0, fun k => h k.succ⟩⟩) β γ).symm
  show HasSum _ (Zf G β γ (m + 2) b c e)
  rw [z, q]
  exact k

/-- **The Frozen Step Theorem.** The block step with the coarse field frozen at the identity has the symmetry of the sides and the spectral form in every direction, for every gauge group, every `β` and every `γ`. -/
theorem symSpec (β γ : ℝ) : Syl.SymSpec (Zf G β γ) where
  s01 a b c e := ((congrArg (Fq G β γ) (by funext μ; fin_cases μ <;> rfl)).trans (Fq_perm β γ ![a * 2 * 2, b * 2 * 2, c * 2 * 2, e * 2 * 2] (Equiv.swap 0 1))).symm
  s12 a b c e := ((congrArg (Fq G β γ) (by funext μ; fin_cases μ <;> rfl)).trans (Fq_perm β γ ![a * 2 * 2, b * 2 * 2, c * 2 * 2, e * 2 * 2] (Equiv.swap 1 2))).symm
  s23 a b c e := ((congrArg (Fq G β γ) (by funext μ; fin_cases μ <;> rfl)).trans (Fq_perm β γ ![a * 2 * 2, b * 2 * 2, c * 2 * 2, e * 2 * 2] (Equiv.swap 2 3))).symm
  spec b c e hb hc he := spec_time β γ hb hc he

/-- **One step is local if one box passes.** The constant of the step in a cube with sides `S` and that in a cube with sides `2 S` then differ, for an equal number of cells, by at most `30 exp(-S / (100 L))`, for every `S ≥ 2 L`. -/
theorem local_step (β γ : ℝ) {L : ℕ} (hL : 256 ≤ L) (pass : Syl.A4 (Zf G β γ) L (2 * L) (2 * L) (2 * L) ≤ 0.058) {S : ℕ} (hS : 2 * L ≤ S) :
    0 ≤ Cube.cube (Zf G β γ) S ∧ Cube.cube (Zf G β γ) S ≤ 30 * Real.exp (-((S : ℝ) / (100 * L))) :=
  ⟨Cube.cube_nonneg (symSpec β γ) (by omega), Cube.cube_decay (symSpec β γ) hL pass hS⟩

end YMGap.Frozen
end
#print axioms YMGap.Frozen.frozen_cyclic
#print axioms YMGap.Frozen.symSpec
#print axioms YMGap.Frozen.local_step

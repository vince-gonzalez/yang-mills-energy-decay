import YMGap.Center
import YMGap.BoxAvg

/-! # The twisted box and its symmetry

`fluxZ` is the partition function in which each plaquette through a set of corners is multiplied by an element `z` of the center with `z * z = 1`. It does not change if the lattice is relabelled.
For the corners at the last time and the last plane of the first side it is the integral of the kernel between a slice and the same slice after the center symmetry. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YangMillsMassGap.LSymm YMGap.Center
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Flux

variable {d : ℕ} {G : UGroup d}

section General
variable {X : Type} [Lattice4D X] [Fintype X] {Y : Type} [Lattice4D Y] [Fintype Y]

/-- Twice the sum over the plaquettes is the sum over ordered pairs of directions. -/
lemma two_sum (T : X → Fin 4 → Fin 4 → ℝ) (h : ∀ x μ ν, T x μ ν = T x ν μ) :
    2 * ∑ p : Plaquette X, T p.site p.dir1 p.dir2 = ∑ x, ∑ μ, ∑ ν, if μ = ν then 0 else T x μ ν := by
  rw [← (plaqEquiv X).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← pair_sum (T x) (h x)]
  congr 1
  exact sum_lt_pairs (fun d => T x d.1 d.2)

/-- The term of a plaquette multiplied by `f`. -/
def term (f : X → Fin 4 → Fin 4 → G.carrier) (U : GaugeConfig G X) (x : X) (μ ν : Fin 4) : ℝ :=
  1 - reTrG G (f x μ ν * (U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, ν⟩ * (U ⟨Lattice4D.shift x ν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹)) / (d : ℝ)

/-- A twist: symmetric in the two directions, central, and of order two. -/
structure Twist (f : X → Fin 4 → Fin 4 → G.carrier) : Prop where
  symm : ∀ x μ ν, f x μ ν = f x ν μ
  central : ∀ x μ ν g, f x μ ν * g = g * f x μ ν
  two : ∀ x μ ν, f x μ ν * f x μ ν = 1

omit [Fintype X] in
lemma term_symm {f : X → Fin 4 → Fin 4 → G.carrier} (hf : Twist f) (U : GaugeConfig G X) (x : X) (μ ν : Fin 4) : term f U x μ ν = term f U x ν μ := by
  unfold term reTrG
  have i : (f x μ ν)⁻¹ = f x μ ν := inv_eq_of_mul_eq_one_left (hf.two x μ ν)
  have e : f x ν μ * (U ⟨x, ν⟩ * U ⟨Lattice4D.shift x ν, μ⟩ * (U ⟨Lattice4D.shift x μ, ν⟩)⁻¹ * (U ⟨x, μ⟩)⁻¹) =
      (f x μ ν * (U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, ν⟩ * (U ⟨Lattice4D.shift x ν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹))⁻¹ := by
    rw [mul_inv_rev, i, hf.symm x ν μ, hf.central]; congr 1; group
  rw [e, re_trace_inv]

/-- The weight with a twist. -/
def fluxW (β : ℝ) (f : X → Fin 4 → Fin 4 → G.carrier) (U : GaugeConfig G X) : ℝ := Real.exp (-(β * ∑ p : Plaquette X, term f U p.site p.dir1 p.dir2))

/-- The partition function with a twist. -/
def fluxZ (β : ℝ) (f : X → Fin 4 → Fin 4 → G.carrier) : ℝ := ∫ U, fluxW β f U ∂(haarConfigG G (Site := X))

/-- Relabelling the lattice does not change the twisted action. -/
lemma act_iso {f : X → Fin 4 → Fin 4 → G.carrier} {g : Y → Fin 4 → Fin 4 → G.carrier} (hf : Twist f) (hg : Twist g) (φ : X ≃ Y) (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ)) (hfg : ∀ x μ ν, f x μ ν = g (φ x) (π μ) (π ν)) (V : GaugeConfig G Y) :
    ∑ p : Plaquette X, term f (fun ℓ => V (linkMap φ π ℓ)) p.site p.dir1 p.dir2 = ∑ p : Plaquette Y, term g V p.site p.dir1 p.dir2 := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [two_sum _ (term_symm hf _), two_sum _ (term_symm hg _)]
  have hp : ∀ x μ ν, term f (fun ℓ => V (linkMap φ π ℓ)) x μ ν = term g V (φ x) (π μ) (π ν) := fun x μ ν => by
    simp only [term, linkMap, Equiv.coe_fn_mk, hφ, hfg]
  simp_rw [hp]
  rw [← φ.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hin : ∀ μ, (∑ ν, if μ = ν then (0 : ℝ) else term g V (φ x) (π μ) (π ν)) = ∑ ν, if π μ = ν then (0 : ℝ) else term g V (φ x) (π μ) ν := fun μ => by
    rw [← Equiv.sum_comp π (fun ν => if π μ = ν then (0 : ℝ) else term g V (φ x) (π μ) ν)]
    simp only [π.injective.eq_iff]
  simp_rw [hin]
  exact Equiv.sum_comp π (fun μ => ∑ ν, if μ = ν then (0 : ℝ) else term g V (φ x) μ ν)

/-- Relabelling the lattice does not change the twisted partition function. -/
theorem flux_iso {f : X → Fin 4 → Fin 4 → G.carrier} {g : Y → Fin 4 → Fin 4 → G.carrier} (hf : Twist f) (hg : Twist g) (φ : X ≃ Y) (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ)) (hfg : ∀ x μ ν, f x μ ν = g (φ x) (π μ) (π ν)) (β : ℝ) : fluxZ β f = fluxZ β g := by
  have h := (measurePreserving_piCongrLeft (fun _ : Link Y => haarG G) (linkMap φ π)).integral_comp' (g := fun V : GaugeConfig G Y => fluxW β g V)
  unfold fluxZ haarConfigG
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun U => ?_)) h
  show fluxW β f U = fluxW β g (MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (linkMap φ π) U)
  have e : U = fun ℓ => MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (linkMap φ π) U (linkMap φ π ℓ) := by
    funext ℓ; exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G.carrier) (linkMap φ π) U ℓ).symm
  have a := act_iso hf hg φ π hφ hfg (MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (linkMap φ π) U)
  rw [← e] at a
  unfold fluxW
  rw [a]
end General

/-- The two directions of the plane of the twist. -/
def plane (μ ν : Fin 4) : Prop := (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)

lemma plane_zero : ∀ k : Fin 3, plane 0 k.succ ↔ k = 0 := by unfold plane; decide

instance (μ ν : Fin 4) : Decidable (plane μ ν) := by unfold plane; infer_instance

/-- The twist `z` on the plaquettes of the plane with corner in `P`. -/
def at' {X : Type} (z : G.carrier) (P : X → Prop) [DecidablePred P] (x : X) (μ ν : Fin 4) : G.carrier := if P x ∧ plane μ ν then z else 1

lemma at_twist {X : Type} {z : G.carrier} (hz : ∀ g, z * g = g * z) (z2 : z * z = 1) (P : X → Prop) [DecidablePred P] : Twist (at' z P) where
  symm x μ ν := by
    have : plane μ ν ↔ plane ν μ := by unfold plane; tauto
    unfold at'; simp only [this]
  central x μ ν g := by unfold at'; split_ifs; exacts [hz g, by rw [one_mul, mul_one]]
  two x μ ν := by unfold at'; split_ifs; exacts [z2, one_mul 1]

section Slices
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {n : ℕ} [NeZero n] {β : ℝ}

/-- The corners at the last time and the last plane of the first side. -/
def corner (x : RTorus n S) : Prop := x.1 = -1 ∧ x.2 0 = -1

instance : DecidablePred (corner (n := n) (S := S)) := fun x => by unfold corner; infer_instance

/-- The center symmetry after the last step. -/
def tw (z : G.carrier) (t : ZMod n) (V : SConfigG G S) : SConfigG G S := if t = -1 then center 0 z V else V

variable {z : G.carrier} (hz : ∀ g, z * g = g * z)

include hz in
/-- The plaquettes, by time slices. -/
lemma flux_slices (U : GaugeConfig G (RTorus n S)) :
    ∑ p : Plaquette (RTorus n S), term (at' z corner) U p.site p.dir1 p.dir2 = ∑ t, (sActionG G (sliceV U t) + tAction (sliceV U t) (tw z t (sliceV U (t + 1))) (sliceW U t)) := by
  rw [← (plaqSplit (n := n) (S := S)).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sActionG tAction
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) (Finset.sum_congr rfl fun e _ => ?_)
  · obtain ⟨y, ⟨⟨k, l⟩, hkl⟩⟩ := q
    show term (at' z corner) U (site t y) k.succ l.succ = 1 - reTrG G (sHol (sliceV U t) (y, ⟨(k, l), hkl⟩)) / (d : ℝ)
    have h : ¬ (corner (site t y) ∧ plane k.succ l.succ) := fun h => h.2.elim (fun a => Fin.succ_ne_zero _ a.1) fun a => Fin.succ_ne_zero _ a.2
    unfold term at'
    rw [if_neg h, one_mul, ← hol_site_spatial U t y hkl]; rfl
  · obtain ⟨y, k⟩ := e
    show term (at' z corner) U (site t y) 0 k.succ = tTerm (sliceV U t) (tw z t (sliceV U (t + 1))) (sliceW U t) (y, k)
    have h := hol_site_temporal U t y k
    unfold term tTerm
    change 1 - reTrG G (_ * plaquetteHolonomy U ⟨site t y, 0, k.succ, Fin.succ_pos k⟩) / (d : ℝ) = _
    rw [h]
    have e : at' z corner (site t y) 0 k.succ * (sliceW U t y * sliceV U (t + 1) (y, k) * (sliceW U t (sshift y k))⁻¹ * (sliceV U t (y, k))⁻¹) =
        sliceW U t y * tw z t (sliceV U (t + 1)) (y, k) * (sliceW U t (sshift y k))⁻¹ * (sliceV U t (y, k))⁻¹ := by
      have ew : tw z t (sliceV U (t + 1)) (y, k) = at' z corner (site t y) 0 k.succ * sliceV U (t + 1) (y, k) := by
        unfold tw at' center
        by_cases ht : t = -1
        · rw [if_pos ht]
          refine congrArg (· * _) (if_congr ⟨?_, ?_⟩ rfl rfl)
          · rintro ⟨hk, hy⟩
            simp only at hk hy
            subst hk
            exact ⟨⟨ht, hy⟩, (plane_zero 0).2 rfl⟩
          · rintro ⟨⟨_, hy⟩, hk⟩
            obtain rfl := (plane_zero k).1 hk
            exact ⟨rfl, hy⟩
        · rw [if_neg ht, if_neg fun a => ht a.1.1, one_mul]
      have c : ∀ g, at' z corner (site t y) 0 k.succ * g = g * at' z corner (site t y) 0 k.succ := fun g => by unfold at'; exact ite_central hz _ g
      rw [ew, ← mul_assoc (sliceW U t y), ← c (sliceW U t y)]
      simp only [mul_assoc]
    rw [e]

end Slices
end YMGap.Flux
end
#print axioms YMGap.Flux.flux_iso
#print axioms YMGap.Flux.flux_slices

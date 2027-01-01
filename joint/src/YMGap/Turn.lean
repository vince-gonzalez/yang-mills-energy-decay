import YMGap.Polar
import YMGap.Rect
import YangMillsMassGap.LatticeSymm

/-! # Exchanging the two directions of the plane

Two lines around the box in time are, after an exchange of two axes, two lines around the box in a slice. -/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YangMillsMassGap.LSymm YMGap.Trail YMGap.Color
noncomputable section
namespace YMGap.Turn

variable {d : ℕ} {G : UGroup d} {β : ℝ}

section General
variable {X : Type} [Lattice4D X] [Fintype X] {Y : Type} [Lattice4D Y] [Fintype Y] (φ : X ≃ Y) (π : Equiv.Perm (Fin 4)) (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ))

include hφ in
omit [Fintype X] [Fintype Y] in
lemma walk_iso (μ : Fin 4) (R : ℕ) : ∀ x, φ (walk x μ R) = walk (φ x) (π μ) R := by
  induction R with
  | zero => intro x; rfl
  | succ R ih => intro x; exact (ih _).trans (by rw [hφ]; rfl)

include hφ in
omit [Fintype X] [Fintype Y] in
lemma run_iso (V : GaugeConfig G Y) (μ : Fin 4) (R : ℕ) : ∀ x, run (fun ℓ => V (linkMap φ π ℓ)) x μ R = run V (φ x) (π μ) R := by
  induction R with
  | zero => intro x; rfl
  | succ R ih =>
    intro x
    show V (linkMap φ π ⟨x, μ⟩) * run (fun ℓ => V (linkMap φ π ℓ)) (Lattice4D.shift x μ) μ R = V ⟨φ x, π μ⟩ * run V (Lattice4D.shift (φ x) (π μ)) (π μ) R
    rw [ih, hφ]; rfl

include hφ in
/-- The integral of an observable after a relabelling. -/
lemma int_iso {A : GaugeConfig G X → ℝ} {B : GaugeConfig G Y → ℝ} (h : ∀ V : GaugeConfig G Y, A (fun ℓ => V (linkMap φ π ℓ)) = B V) :
    ∫ U, boltz β U * A U ∂(haarConfigG G (Site := X)) = ∫ V, boltz β V * B V ∂(haarConfigG G (Site := Y)) := by
  have hp := (measurePreserving_piCongrLeft (fun _ : Link Y => haarG G) (linkMap φ π)).integral_comp' (g := fun V : GaugeConfig G Y => boltz β V * B V)
  unfold haarConfigG
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun U => ?_)) hp
  have e : U = fun ℓ => MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (linkMap φ π) U (linkMap φ π ℓ) := by
    funext ℓ; exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G.carrier) (linkMap φ π) U ℓ).symm
  have a := wilsonAction_iso φ π hφ β (MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (linkMap φ π) U)
  have b := h (MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (linkMap φ π) U)
  rw [← e] at a b
  show boltz β U * A U = boltz β _ * B _
  unfold boltz
  rw [a, b]

/-- The integral with the traces along two lines in direction `μ`, `b` links apart in direction `ν`. -/
def two (G : UGroup d) (β : ℝ) (x : X) (μ ν : Fin 4) (R b : ℕ) : ℝ := ∫ U : GaugeConfig G X, boltz β U * pair (run U x μ R) (run U (walk x ν b) μ R) ∂(haarConfigG G (Site := X))

include hφ in
lemma two_iso (x : X) (μ ν : Fin 4) (R b : ℕ) : two G β x μ ν R b = two G β (φ x) (π μ) (π ν) R b :=
  int_iso φ π hφ (A := fun U => pair (run U x μ R) (run U (walk x ν b) μ R)) (B := fun V => pair (run V (φ x) (π μ) R) (run V (walk (φ x) (π ν) b) (π μ) R)) fun V => by
    show pair (run (fun ℓ => V (linkMap φ π ℓ)) x μ R) (run (fun ℓ => V (linkMap φ π ℓ)) (walk x ν b) μ R) = _
    rw [run_iso φ π hφ, run_iso φ π hφ, walk_iso φ π hφ]
end General

/-- The sides of a slice. -/
abbrev sd (L p q : ℕ) : Fin 3 → ℕ := ![L, p, q]

/-- Exchange the time and the first direction of the slice. -/
def flip (L p q : ℕ) (x : RTorus L (sd L p q)) : RTorus L (sd L p q) :=
  (x.2 0, Fin.cons (α := fun k => ZMod (sd L p q k)) x.1 fun j => x.2 j.succ)

lemma flip_flip (L p q : ℕ) (x : RTorus L (sd L p q)) : flip L p q (flip L p q x) = x := by
  refine Prod.ext rfl (funext fun j => ?_)
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

/-- The exchange as an equivalence. -/
def fl (L p q : ℕ) : RTorus L (sd L p q) ≃ RTorus L (sd L p q) := ⟨flip L p q, flip L p q, flip_flip L p q, flip_flip L p q⟩

lemma fl_shift (L p q : ℕ) [NeZero L] [∀ k, NeZero (sd L p q k)] (x : RTorus L (sd L p q)) (μ : Fin 4) : fl L p q (Lattice4D.shift x μ) = Lattice4D.shift (fl L p q x) (Equiv.swap 0 1 μ) := by
  obtain ⟨t, y⟩ := x
  have e0 : Equiv.swap (0 : Fin 4) 1 0 = (0 : Fin 3).succ := by decide
  have e1 : Equiv.swap (0 : Fin 4) 1 (0 : Fin 3).succ = 0 := by decide
  have e2 : ∀ j : Fin 2, Equiv.swap (0 : Fin 4) 1 (j.succ : Fin 3).succ = (j.succ : Fin 3).succ := by decide
  refine Fin.cases ?_ (fun k => ?_) μ
  · rw [e0]
    refine Prod.ext rfl (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j
    · show t + 1 = t + if (0 : Fin 3) = 0 then 1 else 0
      rw [if_pos rfl]
    · show y j.succ = y j.succ + if (j.succ : Fin 3) = 0 then 1 else 0
      rw [if_neg (Fin.succ_ne_zero j), add_zero]
  · refine Fin.cases ?_ (fun k => ?_) k
    · rw [e1]
      refine Prod.ext ?_ (funext fun j => ?_)
      · show y 0 + (if (0 : Fin 3) = 0 then 1 else 0) = y 0 + 1
        rw [if_pos rfl]
      · refine Fin.cases rfl (fun j => ?_) j
        show y j.succ + (if (j.succ : Fin 3) = 0 then 1 else 0) = y j.succ
        rw [if_neg (Fin.succ_ne_zero j), add_zero]
    · rw [e2]
      refine Prod.ext ?_ (funext fun j => ?_)
      · show y 0 + (if (0 : Fin 3) = k.succ then 1 else 0) = y 0
        rw [if_neg (Fin.succ_ne_zero k).symm, add_zero]
      · refine Fin.cases ?_ (fun j => rfl) j
        show t = t + if (0 : Fin 3) = k.succ then 1 else 0
        rw [if_neg (Fin.succ_ne_zero k).symm, add_zero]

/-- **The exchange of the two pairs of lines.** -/
theorem turn (m p q : ℕ) [∀ k, NeZero (sd (m + 1) p q k)] (b : ℕ) :
    Rect.tl (G := G) (S := sd (m + 1) p q) β m 0 (swalk 0 0 b) = Polar.sl G (sd (m + 1) p q) β m b := by
  have h := two_iso (G := G) (β := β) (fl (m + 1) p q) (Equiv.swap 0 1) (fl_shift (m + 1) p q) ((0, 0) : RTorus (m + 1) (sd (m + 1) p q)) 0 1 (m + 1) b
  have e0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have e1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have o : fl (m + 1) p q ((0, 0) : RTorus (m + 1) (sd (m + 1) p q)) = (0, 0) := by
    refine Prod.ext rfl (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  rw [e0, e1, o] at h
  have w := walk_space (m := m) (S := sd (m + 1) p q) 0 0 b 0
  unfold Rect.tl
  rw [← w]
  exact h

end YMGap.Turn
end
#print axioms YMGap.Turn.turn

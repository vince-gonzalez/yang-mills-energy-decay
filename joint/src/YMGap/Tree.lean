import YMGap.Frozen

/-! # Gauge fixing on the trees of the blocks, and a lower bound for the action

The sites with four even coordinates are the corners. Every other site is joined to a corner by links that start at a site `y` in a direction `μ` with `y_ν` even for all `ν ≤ μ`. These links form a tree in each block, and a gauge transformation which is 1 at the corners makes them 1 (`fixed`).

After that every link is controlled by the plaquettes and the frozen coarse links near it: the sum of the squares of the distances of all links from 1 is at most 766 times the sum over the plaquettes and the coarse links (`hold`). The constant does not depend on the box. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace YMGap.Tree
open YMGap.Layers YMGap.Frozen

/-- A lattice with steps back and with a parity for each coordinate. -/
class Chess (X : Type) [Lattice4D X] where
  back : X → Fin 4 → X
  back_shift : ∀ x μ, back (Lattice4D.shift x μ) μ = x
  shift_back : ∀ x μ, Lattice4D.shift (back x μ) μ = x
  odd : X → Fin 4 → Bool
  odd_shift : ∀ x μ ν, odd (Lattice4D.shift x μ) ν = if ν = μ then !odd x ν else odd x ν

open Chess

variable {X : Type} [Lattice4D X] [Chess X]

lemma odd_back (x : X) (μ ν : Fin 4) : odd (back x μ) ν = if ν = μ then !odd x ν else odd x ν := by
  have h := odd_shift (back x μ) μ ν
  rw [shift_back] at h
  split_ifs with q <;> simp_all

def sh (μ : Fin 4) : X ≃ X := ⟨fun x => Lattice4D.shift x μ, fun x => back x μ, fun x => back_shift x μ, fun x => shift_back x μ⟩

/-- The links of the trees. -/
def tree (l : Link X) : Prop := ∀ ν ≤ l.dir, odd l.site ν = false

instance : DecidablePred (tree (X := X)) := fun l => by unfold tree; infer_instance

/-- The corners. -/
def corner (x : X) : Prop := ∀ ν, odd x ν = false

instance : DecidablePred (corner (X := X)) := fun x => by unfold corner; infer_instance

/-! ## The lower bound -/
section Hold
variable [Fintype X] {δ : X → Fin 4 → ℝ} {P : X → Fin 4 → Fin 4 → ℝ} {R : X → Fin 4 → ℝ}

/-- All odd coordinates, except perhaps the one of the direction, are at least `k`. -/
def lev (k : ℕ) (x : X) (μ : Fin 4) : Prop := ∀ ν, ν ≠ μ → odd x ν = true → k ≤ ν.val

instance (k : ℕ) (x : X) (μ : Fin 4) : Decidable (lev k x μ) := by unfold lev; infer_instance

lemma sq3 {a b c e : ℝ} (e0 : 0 ≤ e) (h : e ≤ a + b + c) : e ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h1 := pow_le_pow_left₀ e0 h 2
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

lemma one_back (d0 : ∀ x μ, 0 ≤ δ x μ) (p0 : ∀ x μ ν, 0 ≤ P x μ ν) (ht : ∀ x μ, tree (⟨x, μ⟩ : Link X) → δ x μ = 0)
    (hp : ∀ x μ ν, μ ≠ ν → δ (Lattice4D.shift x ν) μ ≤ δ x μ + δ (Lattice4D.shift x μ) ν + δ x ν + P x μ ν)
    (x : X) {μ k : Fin 4} (hk : k ≠ μ) (ok : odd x k = false) (hl : ∀ ν, ν ≠ μ → ν < k → odd x ν = false) :
    δ (Lattice4D.shift x k) μ ≤ δ x μ + P x μ k + P (back x μ) k μ := by
  rcases lt_or_gt_of_ne hk with h | h
  · have t1 : tree (⟨x, k⟩ : Link X) := fun ν (hν : ν ≤ k) => by
      rcases eq_or_lt_of_le hν with r | r
      · rw [r]; exact ok
      · exact hl ν (by omega) r
    have t2 : tree (⟨Lattice4D.shift x μ, k⟩ : Link X) := fun ν (hν : ν ≤ k) => by
      show odd (Lattice4D.shift x μ) ν = false
      rw [odd_shift, if_neg (by omega)]; exact t1 ν hν
    have := hp x μ k hk.symm
    rw [ht _ _ t1, ht _ _ t2] at this
    linarith [p0 (back x μ) k μ]
  · by_cases om : odd x μ = false
    · have t : tree (⟨Lattice4D.shift x k, μ⟩ : Link X) := fun ν (hν : ν ≤ μ) => by
        show odd (Lattice4D.shift x k) ν = false
        rw [odd_shift, if_neg (by omega)]
        by_cases r : ν = μ
        · rw [r]; exact om
        · exact hl ν r (by omega)
      rw [ht _ _ t]
      linarith [d0 x μ, p0 x μ k, p0 (back x μ) k μ]
    · have zo : ∀ ν, ν ≤ k → odd (back x μ) ν = false := fun ν hν => by
        rw [odd_back]
        split_ifs with r
        · rw [r]; simpa using om
        · rcases eq_or_lt_of_le hν with q | q
          · rw [q]; exact ok
          · exact hl ν r q
      have t1 : tree (⟨back x μ, k⟩ : Link X) := fun ν hν => zo ν hν
      have t2 : tree (⟨back x μ, μ⟩ : Link X) := fun ν (hν : ν ≤ μ) => zo ν (by omega)
      have t3 : tree (⟨Lattice4D.shift (back x μ) k, μ⟩ : Link X) := fun ν (hν : ν ≤ μ) => by
        show odd (Lattice4D.shift (back x μ) k) ν = false
        rw [odd_shift, if_neg (by omega)]; exact zo ν (by omega)
      have t4 : tree (⟨Lattice4D.shift x μ, k⟩ : Link X) := fun ν (hν : ν ≤ k) => by
        show odd (Lattice4D.shift x μ) ν = false
        rw [odd_shift]
        split_ifs with r
        · rw [r]; simpa using om
        · rcases eq_or_lt_of_le hν with q | q
          · rw [q]; exact ok
          · exact hl ν r q
      have a := hp x μ k hk.symm
      have b := hp (back x μ) k μ hk
      rw [shift_back, ht _ _ t1, ht _ _ t2, ht _ _ t3] at b
      rw [ht _ _ t4] at a
      linarith

/-- **The Holding Lemma.** -/
theorem hold (d0 : ∀ x μ, 0 ≤ δ x μ) (p0 : ∀ x μ ν, 0 ≤ P x μ ν) (r0 : ∀ x μ, 0 ≤ R x μ) (ht : ∀ x μ, tree (⟨x, μ⟩ : Link X) → δ x μ = 0)
    (hp : ∀ x μ ν, μ ≠ ν → δ (Lattice4D.shift x ν) μ ≤ δ x μ + δ (Lattice4D.shift x μ) ν + δ x ν + P x μ ν)
    (hr : ∀ x μ, corner x → δ (Lattice4D.shift x μ) μ ≤ δ x μ + R x μ) :
    ∑ x, ∑ μ, δ x μ ^ 2 ≤ 766 * (∑ x, ∑ μ, ∑ ν, P x μ ν ^ 2 + ∑ x, ∑ μ, if corner x then R x μ ^ 2 else 0) := by
  set QP := ∑ x, ∑ μ, ∑ ν, P x μ ν ^ 2 with hQP
  set QR := ∑ x, ∑ μ : Fin 4, if corner x then R x μ ^ 2 else 0 with hQR
  set E : ℕ → ℝ := fun k => ∑ μ : Fin 4, ∑ x, if lev k x μ then δ x μ ^ 2 else 0 with hE
  have top : E 4 ≤ QR := by
    rw [hQR, Finset.sum_comm]
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [← (sh (X := X) μ).sum_comp]
    refine Finset.sum_le_sum fun x _ => ?_
    show (if lev 4 (Lattice4D.shift x μ) μ then δ (Lattice4D.shift x μ) μ ^ 2 else 0) ≤ _
    by_cases h : lev 4 (Lattice4D.shift x μ) μ
    · rw [if_pos h]
      have o : ∀ ν, ν ≠ μ → odd x ν = false := fun ν hν => by
        by_contra q
        have := h ν hν (by rw [odd_shift, if_neg hν]; simpa using q)
        omega
      by_cases om : odd x μ = false
      · have cx : corner x := fun ν => by
          by_cases r : ν = μ
          · rw [r]; exact om
          · exact o ν r
        rw [if_pos cx]
        have a := hr x μ cx
        rw [ht x μ fun ν _ => cx ν, zero_add] at a
        exact pow_le_pow_left₀ (d0 _ _) a 2
      · have t : tree (⟨Lattice4D.shift x μ, μ⟩ : Link X) := fun ν _ => by
          show odd (Lattice4D.shift x μ) ν = false
          rw [odd_shift]
          split_ifs with r
          · rw [r]; simpa using om
          · exact o ν r
        rw [ht _ _ t, zero_pow two_ne_zero]
        split_ifs <;> positivity
    · rw [if_neg h]; split_ifs <;> positivity
  have pa : ∀ (k μ : Fin 4), ∑ x, P x μ k ^ 2 ≤ ∑ x, ∑ ν, P x μ ν ^ 2 := fun k μ =>
    Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun ν => P x μ ν ^ 2) (fun ν _ => sq_nonneg _) (Finset.mem_univ k)
  have step : ∀ k : Fin 4, E k.val ≤ 4 * E (k.val + 1) + 6 * QP := fun k => by
    have t : ∀ μ : Fin 4, ∑ x, (if lev k.val x μ then δ x μ ^ 2 else 0) ≤ 4 * ∑ x, (if lev (k.val + 1) x μ then δ x μ ^ 2 else 0) + 3 * ∑ x, P x μ k ^ 2 + 3 * ∑ x, P x k μ ^ 2 := fun μ => by
      have s1 : ∀ x : X, (if lev k.val x μ then δ x μ ^ 2 else 0) ≤ (if lev (k.val + 1) x μ then δ x μ ^ 2 else 0) + (if lev k.val x μ ∧ k ≠ μ ∧ odd x k = true then δ x μ ^ 2 else 0) := fun x => by
        by_cases h : lev k.val x μ
        · rw [if_pos h]
          by_cases h2 : k ≠ μ ∧ odd x k = true
          · have e : (if lev k.val x μ ∧ k ≠ μ ∧ odd x k = true then δ x μ ^ 2 else 0) = δ x μ ^ 2 := if_pos ⟨h, h2⟩
            rw [e]; split_ifs <;> nlinarith [sq_nonneg (δ x μ)]
          · have l : lev (k.val + 1) x μ := fun ν hν oν => by
              have a := h ν hν oν
              have b : ν ≠ k := fun q => h2 ⟨q ▸ hν, q ▸ oν⟩
              have : ν.val ≠ k.val := fun q => b (Fin.ext q)
              omega
            have e : (if lev (k.val + 1) x μ then δ x μ ^ 2 else 0) = δ x μ ^ 2 := if_pos l
            rw [e]; split_ifs <;> nlinarith [sq_nonneg (δ x μ)]
        · rw [if_neg h]; split_ifs <;> nlinarith [sq_nonneg (δ x μ)]
      have s2 : ∑ x, (if lev k.val x μ ∧ k ≠ μ ∧ odd x k = true then δ x μ ^ 2 else 0) ≤ ∑ x, (3 * (if lev (k.val + 1) x μ then δ x μ ^ 2 else 0) + 3 * P x μ k ^ 2 + 3 * P (back x μ) k μ ^ 2) := by
        rw [← (sh (X := X) k).sum_comp]
        refine Finset.sum_le_sum fun x _ => ?_
        show (if lev k.val (Lattice4D.shift x k) μ ∧ k ≠ μ ∧ odd (Lattice4D.shift x k) k = true then δ (Lattice4D.shift x k) μ ^ 2 else 0) ≤ _
        by_cases h : lev k.val (Lattice4D.shift x k) μ ∧ k ≠ μ ∧ odd (Lattice4D.shift x k) k = true
        · obtain ⟨h1, h2, h3⟩ := h
          rw [if_pos ⟨h1, h2, h3⟩]
          rw [odd_shift, if_pos rfl] at h3
          have ok : odd x k = false := by simpa using h3
          have hl : ∀ ν, ν ≠ μ → ν < k → odd x ν = false := fun ν hν hk => by
            by_contra q
            have := h1 ν hν (by rw [odd_shift, if_neg (by omega)]; simpa using q)
            omega
          have l1 : lev (k.val + 1) x μ := fun ν hν oν => by
            by_contra q
            rcases eq_or_ne ν k with r | r
            · rw [r, ok] at oν; exact absurd oν (by simp)
            · have : ν.val ≠ k.val := fun q => r (Fin.ext q)
              rw [hl ν hν (by omega)] at oν; exact absurd oν (by simp)
          rw [if_pos l1]
          have := sq3 (d0 _ _) (one_back d0 p0 ht hp x h2 ok hl)
          linarith
        · rw [if_neg h]; split_ifs <;> positivity
      have s3 : ∑ x, P (back x μ) k μ ^ 2 = ∑ x, P x k μ ^ 2 := (sh (X := X) μ).symm.sum_comp fun x => P x k μ ^ 2
      have s4 := (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => s1 x)
      rw [Finset.sum_add_distrib] at s4
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, s3] at s2
      linarith
    have q1 : ∑ μ, ∑ x, P x μ k ^ 2 ≤ QP := by rw [hQP, Finset.sum_comm (s := Finset.univ (α := X))]; exact Finset.sum_le_sum fun μ _ => pa k μ
    have q2 : ∑ μ, ∑ x, P x k μ ^ 2 ≤ QP := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun κ => ∑ ν, P x κ ν ^ 2) (fun κ _ => Finset.sum_nonneg fun ν _ => sq_nonneg _) (Finset.mem_univ k)
    have := Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) => t μ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at this
    show E k.val ≤ _
    simp only [hE]
    linarith
  have all : ∑ x, ∑ μ, δ x μ ^ 2 = E 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => (if_pos fun ν _ _ => Nat.zero_le _).symm
  have a0 := step 0
  have a1 := step 1
  have a2 := step 2
  have a3 := step 3
  have v1 : (1 : Fin 4).val = 1 := rfl
  have v2 : (2 : Fin 4).val = 2 := rfl
  have v3 : (3 : Fin 4).val = 3 := rfl
  have v0 : (0 : Fin 4).val = 0 := rfl
  rw [v0] at a0; rw [v1] at a1; rw [v2] at a2; rw [v3] at a3
  norm_num at a0 a1 a2 a3
  have z1 : 0 ≤ QP := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have z2 : 0 ≤ QR := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  rw [all]; linarith
end Hold

/-! ## The gauge -/
section Gauge
variable {d : ℕ} {G : UGroup d} [Fintype X]

/-- A change of variables by a gauge transformation that only reads the links in `D`, applied to the other links. -/
def turn (D : Link X → Prop) [DecidablePred D] (h : GaugeConfig G X → X → G.carrier) (U : GaugeConfig G X) : GaugeConfig G X := fun l => if D l then U l else gaugeAction (h U) U l

theorem turn_int (D : Link X → Prop) [DecidablePred D] {h : GaugeConfig G X → X → G.carrier} (hc : Continuous h) (hD : ∀ U V, (∀ l, D l → U l = V l) → h U = h V)
    {F : GaugeConfig G X → ℝ} (hF : Continuous F) : ∫ U, F (turn D h U) ∂(haarConfigG G (Site := X)) = ∫ U, F U ∂(haarConfigG G (Site := X)) := by
  have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link X => haarG G) D
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link X => G.carrier) D
  have mps := mp.symm
  have sc : Continuous (e.symm : _ → GaugeConfig G X) := by
    refine continuous_pi fun l => ?_
    show Continuous fun p : ((i : {x // D x}) → G.carrier) × ((i : {x // ¬D x}) → G.carrier) => if h : D l then p.1 ⟨l, h⟩ else p.2 ⟨l, h⟩
    by_cases hl : D l
    · simp only [dif_pos hl]; fun_prop
    · simp only [dif_neg hl]; fun_prop
  have tc : Continuous (turn D h) := by
    refine continuous_pi fun l => ?_
    unfold turn gaugeAction
    by_cases hl : D l
    · simp only [if_pos hl]; exact continuous_apply l
    · simp only [if_neg hl]
      exact (((continuous_apply _).comp hc).mul (continuous_apply l)).mul ((continuous_apply _).comp hc).inv
  have i1 : Integrable (fun p => F (turn D h (e.symm p))) ((Measure.pi fun _ : {x // D x} => haarG G).prod (Measure.pi fun _ : {x // ¬D x} => haarG G)) := ci ((hF.comp tc).comp sc)
  have i2 : Integrable (fun p => F (e.symm p)) ((Measure.pi fun _ : {x // D x} => haarG G).prod (Measure.pi fun _ : {x // ¬D x} => haarG G)) := ci (hF.comp sc)
  unfold haarConfigG
  rw [← mps.integral_comp' (g := fun U => F (turn D h U)), ← mps.integral_comp' (g := F),
    integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  show ∫ b, F (turn D h (e.symm (a, b))) ∂(Measure.pi fun _ => haarG G) = ∫ b, F (e.symm (a, b)) ∂(Measure.pi fun _ => haarG G)
  set g := h (e.symm (a, fun _ => 1)) with hg
  have gb : ∀ b, h (e.symm (a, b)) = g := fun b => hD _ _ fun l hl => by
    show (if q : D l then a ⟨l, q⟩ else b ⟨l, q⟩) = if q : D l then a ⟨l, q⟩ else (1 : G.carrier)
    rw [dif_pos hl, dif_pos hl]
  have m : MeasurePreserving (fun (b : {x // ¬D x} → G.carrier) l => g l.1.site * b l * (g (Lattice4D.shift l.1.site l.1.dir))⁻¹) (Measure.pi fun _ => haarG G) (Measure.pi fun _ => haarG G) :=
    measurePreserving_pi _ _ fun l => (measurePreserving_mul_right (haarG G) _).comp (measurePreserving_mul_left (haarG G) _)
  have fa : Continuous fun b : {x // ¬D x} → G.carrier => F (e.symm (a, b)) := (hF.comp sc).comp (Continuous.prodMk_right a)
  rw [← m.map_eq, integral_map m.measurable.aemeasurable fa.aestronglyMeasurable, m.map_eq]
  refine integral_congr_ae (Eventually.of_forall fun b => congrArg F (funext fun l => ?_))
  by_cases hl : D l
  · show (if D l then e.symm (a, b) l else _) = if q : D l then a ⟨l, q⟩ else _
    rw [if_pos hl, dif_pos hl]
    show (if q : D l then a ⟨l, q⟩ else b ⟨l, q⟩) = _
    rw [dif_pos hl]
  · show (if D l then _ else h (e.symm (a, b)) l.site * (if q : D l then a ⟨l, q⟩ else b ⟨l, q⟩) * (h (e.symm (a, b)) (Lattice4D.shift l.site l.dir))⁻¹) = if q : D l then a ⟨l, q⟩ else g l.site * b ⟨l, q⟩ * (g (Lattice4D.shift l.site l.dir))⁻¹
    rw [if_neg hl, dif_neg hl, dif_neg hl, gb]

/-- Put 1 on the links in `C`. -/
def put (C : Link X → Prop) [DecidablePred C] (U : GaugeConfig G X) : GaugeConfig G X := fun l => if C l then 1 else U l

lemma put_cont (C : Link X → Prop) [DecidablePred C] : Continuous (put (G := G) C) := by
  refine continuous_pi fun l => ?_
  unfold put
  by_cases h : C l
  · simp only [if_pos h]; exact continuous_const
  · simp only [if_neg h]; exact continuous_apply l

/-- The tree links in the directions at least `k`. -/
def part (k : ℕ) (l : Link X) : Prop := tree l ∧ k ≤ l.dir.val

instance (k : ℕ) : DecidablePred (part (X := X) k) := fun l => by unfold part; infer_instance

/-- The gauge transformation for the direction `μ`. -/
def comb (μ : Fin 4) (U : GaugeConfig G X) (x : X) : G.carrier := if odd x μ = true ∧ ∀ ν < μ, odd x ν = false then U ⟨back x μ, μ⟩ else 1

lemma comb_cont (μ : Fin 4) : Continuous (comb (G := G) (X := X) μ) := by
  refine continuous_pi fun x => ?_
  unfold comb
  by_cases h : odd x μ = true ∧ ∀ ν < μ, odd x ν = false
  · simp only [if_pos h]; exact continuous_apply _
  · simp only [if_neg h]; exact continuous_const

lemma comb_step {f : GaugeConfig G X → ℝ} (hf : Continuous f) (inv : ∀ (g : X → G.carrier) U, (∀ x, corner x → g x = 1) → f (gaugeAction g U) = f U) (μ : Fin 4) :
    ∫ U, f (put (part (μ.val + 1)) U) ∂(haarConfigG G (Site := X)) = ∫ U, f (put (part μ.val) U) ∂(haarConfigG G (Site := X)) := by
  set D : Link X → Prop := fun l => tree l ∧ l.dir = μ with hD
  have ty : ∀ x : X, (odd x μ = true ∧ ∀ ν < μ, odd x ν = false) → D ⟨back x μ, μ⟩ := fun x hx => ⟨fun ν (hν : ν ≤ μ) => by
    show odd (back x μ) ν = false
    rw [odd_back]
    split_ifs with r
    · rw [r, hx.1]; rfl
    · exact hx.2 ν (by omega), rfl⟩
  refine Eq.trans ?_ (turn_int D (comb_cont (G := G) (X := X) μ) (fun U V h => funext fun x => by
    unfold comb
    split_ifs with q
    · exact h _ (ty x q)
    · rfl) (hf.comp (put_cont (G := G) (part μ.val))))
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show f (put (part (μ.val + 1)) U) = f (put (part μ.val) (turn D (comb μ) U))
  rw [← inv (comb μ U) (put (part (μ.val + 1)) U) fun x hx => by unfold comb; rw [if_neg fun q => by rw [hx μ] at q; exact absurd q.1 (by simp)]]
  congr 1
  funext l
  obtain ⟨y, κ⟩ := l
  by_cases h1 : part (μ.val + 1) (⟨y, κ⟩ : Link X)
  · -- a link that is already 1
    have h0 : part μ.val (⟨y, κ⟩ : Link X) := ⟨h1.1, Nat.le_of_succ_le h1.2⟩
    have lt : μ < κ := h1.2
    have e1 : odd y μ = false := h1.1 μ lt.le
    have g1 : comb μ U y = 1 := by unfold comb; rw [if_neg fun q => by rw [e1] at q; exact absurd q.1 (by simp)]
    have g2 : comb μ U (Lattice4D.shift y κ) = 1 := by
      unfold comb; rw [if_neg fun q => ?_]
      have := q.1
      rw [odd_shift, if_neg (by omega), e1] at this; exact absurd this (by simp)
    show comb μ U y * (if part (μ.val + 1) (⟨y, κ⟩ : Link X) then 1 else U ⟨y, κ⟩) * (comb μ U (Lattice4D.shift y κ))⁻¹ = if part μ.val (⟨y, κ⟩ : Link X) then 1 else _
    rw [if_pos h1, if_pos h0, g1, g2]; simp
  · by_cases h0 : part μ.val (⟨y, κ⟩ : Link X)
    · -- a link that becomes 1
      have e : κ = μ := by
        by_contra q
        exact h1 ⟨h0.1, by have a : μ.val ≤ κ.val := h0.2; have : κ.val ≠ μ.val := fun r => q (Fin.ext r); show μ.val + 1 ≤ κ.val; omega⟩
      subst e
      have ev : ∀ ν ≤ κ, odd y ν = false := h0.1
      have g1 : comb κ U y = 1 := by unfold comb; rw [if_neg fun q => by rw [ev κ le_rfl] at q; exact absurd q.1 (by simp)]
      have g2 : comb κ U (Lattice4D.shift y κ) = U ⟨y, κ⟩ := by
        unfold comb
        rw [if_pos ⟨by rw [odd_shift, if_pos rfl, ev κ le_rfl]; rfl, fun ν hν => by rw [odd_shift, if_neg (by omega)]; exact ev ν hν.le⟩, back_shift]
      show comb κ U y * (if part (κ.val + 1) (⟨y, κ⟩ : Link X) then 1 else U ⟨y, κ⟩) * (comb κ U (Lattice4D.shift y κ))⁻¹ = if part κ.val (⟨y, κ⟩ : Link X) then 1 else _
      rw [if_neg h1, if_pos h0, g1, g2, one_mul, mul_inv_cancel]
    · have nD : ¬ D (⟨y, κ⟩ : Link X) := fun q => h0 ⟨q.1, by show μ.val ≤ κ.val; rw [show κ = μ from q.2]⟩
      show comb μ U y * (if part (μ.val + 1) (⟨y, κ⟩ : Link X) then 1 else U ⟨y, κ⟩) * (comb μ U (Lattice4D.shift y κ))⁻¹ = if part μ.val (⟨y, κ⟩ : Link X) then 1 else if D ⟨y, κ⟩ then U ⟨y, κ⟩ else comb μ U y * U ⟨y, κ⟩ * (comb μ U (Lattice4D.shift y κ))⁻¹
      rw [if_neg h1, if_neg h0, if_neg nD]

/-- **The Gauge Lemma.** A function that does not change under gauge transformations which are 1 at the corners has the same mean when the links of the trees are put to 1. -/
theorem fixed {f : GaugeConfig G X → ℝ} (hf : Continuous f) (inv : ∀ (g : X → G.carrier) U, (∀ x, corner x → g x = 1) → f (gaugeAction g U) = f U) :
    ∫ U, f U ∂(haarConfigG G (Site := X)) = ∫ U, f (put tree U) ∂(haarConfigG G (Site := X)) := by
  have a3 := comb_step hf inv 3
  have a2 := comb_step hf inv 2
  have a1 := comb_step hf inv 1
  have a0 := comb_step hf inv 0
  have p4 : ∀ U : GaugeConfig G X, put (part 4) U = U := fun U => funext fun l => if_neg fun q => by have := q.2; omega
  have p0 : ∀ U : GaugeConfig G X, put (part 0) U = put tree U := fun U => funext fun l => by
    unfold put
    by_cases h : tree l
    · rw [if_pos h, if_pos ⟨h, Nat.zero_le _⟩]
    · rw [if_neg h, if_neg fun q => h q.1]
  have e3 : ∫ U, f U ∂(haarConfigG G (Site := X)) = ∫ U, f (put (part 3) U) ∂(haarConfigG G (Site := X)) := by
    refine Eq.trans ?_ a3
    exact integral_congr_ae (Eventually.of_forall fun U => congrArg f (p4 U).symm)
  rw [e3]
  refine a2.trans (a1.trans (a0.trans ?_))
  exact integral_congr_ae (Eventually.of_forall fun U => congrArg f (p0 U))

/-- The frozen weight does not change under these gauge transformations. -/
lemma frozen_inv (β γ : ℝ) (g : X → G.carrier) (U : GaugeConfig G X) (hg : ∀ x, corner x → g x = 1) :
    Real.exp (-(γ * pin corner (gaugeAction g U))) * boltz β (gaugeAction g U) = Real.exp (-(γ * pin corner U)) * boltz β U := by
  have b : boltz β (gaugeAction g U) = boltz β U := by unfold boltz; rw [wilsonAction_gauge]
  have p : pin corner (gaugeAction g U) = pin corner U := by
    unfold pin
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => ?_
    by_cases h : corner x
    · rw [if_pos h, if_pos h]
      have h2 : corner (Lattice4D.shift (Lattice4D.shift x μ) μ) := fun ν => by
        rw [odd_shift, odd_shift]
        split_ifs <;> simp [h ν]
      congr 1
      show g x * U ⟨x, μ⟩ * (g (Lattice4D.shift x μ))⁻¹ * (g (Lattice4D.shift x μ) * U ⟨Lattice4D.shift x μ, μ⟩ * (g (Lattice4D.shift (Lattice4D.shift x μ) μ))⁻¹) = _
      rw [hg x h, hg _ h2]; group
    · rw [if_neg h, if_neg h]
  rw [b, p]

theorem frozen_fixed (β γ : ℝ) : frz G β γ (corner (X := X)) = ∫ U, Real.exp (-(γ * pin corner (put tree U))) * boltz β (put tree U) ∂(haarConfigG G (Site := X)) :=
  fixed (f := fun U => Real.exp (-(γ * pin corner U)) * boltz β U) ((Real.continuous_exp.comp (continuous_const.mul (pin_cont _)).neg).mul (Real.continuous_exp.comp (continuous_wilsonAction β).neg)) fun g U hg => frozen_inv β γ g U hg
end Gauge

end YMGap.Tree
end
#print axioms YMGap.Tree.hold
#print axioms YMGap.Tree.frozen_fixed

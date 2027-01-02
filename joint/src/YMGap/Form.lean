import YMGap.Tree
import YMGap.Gauss

/-! # The quadratic form of the frozen step

At weak coupling the frozen action in the gauge of the trees is a sum of squares of linear functions, each of which reads the links of one plaquette or of one coarse link. The form is at least `1 / κ` and at most `C`, for every box (`low`, `high`), and its operator moves the support by at most two steps (`spread`). On a box of twice the length the traces of the first powers are exactly twice as large, because a short closed walk does not see the length (`twice`). -/

set_option autoImplicit false
open Finset YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace YMGap.Form
open YMGap.Tree Chess YMGap.Gauss

variable {X : Type} [Lattice4D X] [Chess X]

/-- Each link carries three numbers. -/
abbrev Fld (X : Type) := Link X × Fin 3 → ℝ

/-- The field in the gauge of the trees. -/
def cl (w : Fld X) (x : X) (μ : Fin 4) (i : Fin 3) : ℝ := if tree (⟨x, μ⟩ : Link X) then 0 else w (⟨x, μ⟩, i)

/-- The plaquette. -/
def da (w : Fld X) (x : X) (μ ν : Fin 4) (i : Fin 3) : ℝ := cl w x μ i + cl w (Lattice4D.shift x μ) ν i - cl w (Lattice4D.shift x ν) μ i - cl w x ν i

/-- The coarse link. -/
def pa (w : Fld X) (x : X) (μ : Fin 4) (i : Fin 3) : ℝ := cl w x μ i + cl w (Lattice4D.shift x μ) μ i

/-- The part of the form at the site `x`. -/
def loc (g : ℝ) (x : X) (w u : Fld X) : ℝ :=
  ∑ i, ((∑ μ, ∑ ν, if μ < ν then da w x μ ν i * da u x μ ν i else 0) + g * (∑ μ, if corner x then pa w x μ i * pa u x μ i else 0) + ∑ μ, if tree (⟨x, μ⟩ : Link X) then w (⟨x, μ⟩, i) * u (⟨x, μ⟩, i) else 0)

lemma cl_add (w u : Fld X) (x : X) (μ : Fin 4) (i : Fin 3) : cl (w + u) x μ i = cl w x μ i + cl u x μ i := by unfold cl; split_ifs <;> simp
lemma cl_smul (r : ℝ) (w : Fld X) (x : X) (μ : Fin 4) (i : Fin 3) : cl (r • w) x μ i = r * cl w x μ i := by unfold cl; split_ifs <;> simp

lemma loc_add (g : ℝ) (x : X) (w w' u : Fld X) : loc g x (w + w') u = loc g x w u + loc g x w' u := by
  unfold loc da pa
  simp only [cl_add, Pi.add_apply]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e1 : ∀ a b c e a' b' c' e' f : ℝ, (a + a' + (b + b') - (c + c') - (e + e')) * f = (a + b - c - e) * f + (a' + b' - c' - e') * f := fun _ _ _ _ _ _ _ _ _ => by ring
  have e2 : ∀ a b a' b' f : ℝ, (a + a' + (b + b')) * f = (a + b) * f + (a' + b') * f := fun _ _ _ _ _ => by ring
  have i1 : ∀ (p : Prop) [Decidable p] (a b : ℝ), (if p then a + b else 0) = (if p then a else 0) + if p then b else 0 := fun p _ a b => by split_ifs <;> simp
  simp only [e1, e2, add_mul, i1, sum_add_distrib]
  ring

lemma loc_smul (g : ℝ) (x : X) (r : ℝ) (w u : Fld X) : loc g x (r • w) u = r * loc g x w u := by
  unfold loc da pa
  simp only [cl_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e1 : ∀ a b c e f : ℝ, (r * a + r * b - r * c - r * e) * f = r * ((a + b - c - e) * f) := fun _ _ _ _ _ => by ring
  have e2 : ∀ a b f : ℝ, (r * a + r * b) * f = r * ((a + b) * f) := fun _ _ _ => by ring
  have i1 : ∀ (p : Prop) [Decidable p] (a : ℝ), (if p then r * a else 0) = r * if p then a else 0 := fun p _ a => by split_ifs <;> simp
  simp only [e1, e2, mul_assoc, i1, ← mul_sum]
  ring

lemma loc_symm (g : ℝ) (x : X) (w u : Fld X) : loc g x w u = loc g x u w := by
  unfold loc
  simp only [mul_comm (da w _ _ _ _), mul_comm (pa w _ _ _), mul_comm (w _)]

/-- The near links of a site. -/
def near (x : X) (l : Link X) : Prop := l.site = x ∨ ∃ μ, l.site = Lattice4D.shift x μ

lemma loc_zero (g : ℝ) (x : X) (w u : Fld X) (h : ∀ l i, near x l → w (l, i) = 0) : loc g x w u = 0 := by
  have a : ∀ μ i, cl w x μ i = 0 := fun μ i => by
    unfold cl
    split_ifs
    · rfl
    · exact h _ i (Or.inl rfl)
  have b : ∀ κ μ i, cl w (Lattice4D.shift x κ) μ i = 0 := fun κ μ i => by
    unfold cl
    split_ifs
    · rfl
    · exact h _ i (Or.inr ⟨κ, rfl⟩)
  have c : ∀ μ i, w (⟨x, μ⟩, i) = 0 := fun μ i => h _ i (Or.inl rfl)
  unfold loc da pa
  simp [a, b, c]

variable [Fintype X] [DecidableEq X]

/-- The form. -/
def form (g : ℝ) (w u : Fld X) : ℝ := ∑ x, loc g x w u

/-- The form as a bilinear map. -/
def bil (g : ℝ) : Fld X →ₗ[ℝ] Fld X →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (form g) (fun w w' u => by unfold form; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => loc_add g x w w' u)
    (fun r w u => by unfold form; rw [smul_eq_mul, mul_sum]; exact sum_congr rfl fun x _ => loc_smul g x r w u)
    (fun w u u' => by unfold form; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [loc_symm, loc_add, loc_symm g x u, loc_symm g x u'])
    (fun r w u => by unfold form; rw [smul_eq_mul, mul_sum]; exact sum_congr rfl fun x _ => by rw [loc_symm, loc_smul, loc_symm g x u])

/-- The operator of the form. -/
def op (g : ℝ) : Sp (Link X × Fin 3) →ₗ[ℝ] Sp (Link X × Fin 3) where
  toFun w := WithLp.toLp 2 fun r => bil g w.ofLp (Pi.single r 1)
  map_add' w u := by ext r; simp
  map_smul' c w := by ext r; simp

lemma op_apply (g : ℝ) (w : Sp (Link X × Fin 3)) (r : Link X × Fin 3) : (op g w).ofLp r = form g w.ofLp (Pi.single r 1) := rfl

lemma op_inner (g : ℝ) (w u : Sp (Link X × Fin 3)) : ⟪op g w, u⟫ = form g w.ofLp u.ofLp := by
  have e : u.ofLp = ∑ r, u.ofLp r • (Pi.single r 1 : Fld X) := by
    funext s; simp [Finset.sum_apply, Pi.single_apply]
  have h : form g w.ofLp u.ofLp = bil g w.ofLp u.ofLp := rfl
  rw [h, e, map_sum, PiLp.inner_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul]
  show u.ofLp r * (op g w).ofLp r = u.ofLp r * form g w.ofLp (Pi.single r 1)
  rw [op_apply]

lemma op_symm (g : ℝ) : (op (X := X) g).IsSymmetric := fun w u => by
  rw [op_inner, real_inner_comm, op_inner]
  exact sum_congr rfl fun x _ => loc_symm g x _ _

/-! ## Bounds -/

/-- The Holding Lemma with plaquettes in one order. -/
theorem hold2 {δ : X → Fin 4 → ℝ} {P : X → Fin 4 → Fin 4 → ℝ} {R : X → Fin 4 → ℝ} (d0 : ∀ x μ, 0 ≤ δ x μ) (p0 : ∀ x μ ν, 0 ≤ P x μ ν) (r0 : ∀ x μ, 0 ≤ R x μ)
    (ps : ∀ x μ ν, P x μ ν = P x ν μ) (ht : ∀ x μ, tree (⟨x, μ⟩ : Link X) → δ x μ = 0)
    (hp : ∀ x μ ν, μ ≠ ν → δ (Lattice4D.shift x ν) μ ≤ δ x μ + δ (Lattice4D.shift x μ) ν + δ x ν + P x μ ν)
    (hr : ∀ x μ, corner x → δ (Lattice4D.shift x μ) μ ≤ δ x μ + R x μ) :
    ∑ x, ∑ μ, δ x μ ^ 2 ≤ 766 * (2 * ∑ x, ∑ μ, ∑ ν, (if μ < ν then P x μ ν ^ 2 else 0) + ∑ x, ∑ μ, if corner x then R x μ ^ 2 else 0) := by
  have h := hold (P := fun x μ ν => if μ = ν then 0 else P x μ ν) d0 (fun x μ ν => by split_ifs; exacts [le_rfl, p0 x μ ν]) r0 ht
    (fun x μ ν hn => by rw [if_neg hn]; exact hp x μ ν hn) hr
  have e : ∑ x, ∑ μ, ∑ ν, (if μ = ν then 0 else P x μ ν) ^ 2 = 2 * ∑ x, ∑ μ, ∑ ν, if μ < ν then P x μ ν ^ 2 else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have s : ∀ μ ν, (if μ = ν then 0 else P x μ ν) ^ 2 = (if μ < ν then P x μ ν ^ 2 else 0) + if ν < μ then P x ν μ ^ 2 else 0 := fun μ ν => by
      rcases lt_trichotomy μ ν with q | q | q
      · rw [if_neg q.ne, if_pos q, if_neg q.not_gt, add_zero]
      · subst q; simp
      · rw [if_neg q.ne', if_neg q.not_gt, if_pos q, zero_add, ps]
    simp only [s, sum_add_distrib]
    rw [sum_comm (f := fun μ ν => if ν < μ then P x ν μ ^ 2 else 0)]; ring
  rw [e] at h; exact h

/-- The constant of the lower bound. -/
def kap (g : ℝ) : ℝ := 1532 * (1 + 1 / g)

lemma kap_pos {g : ℝ} (g0 : 0 < g) : 0 < kap g := by unfold kap; positivity

/-- How the lower bound follows from the three parts. -/
lemma weigh {g A B T N : ℝ} (g0 : 0 < g) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (T0 : 0 ≤ T) (h : N ≤ 766 * (2 * A + B)) : T + N ≤ kap g * (A + g * B + T) := by
  have i : 0 < 1 / g := by positivity
  have j : 1 / g * (g * B) = B := by field_simp
  unfold kap
  nlinarith [mul_nonneg i.le A0, mul_nonneg i.le T0, mul_nonneg g0.le B0]

/-- The three parts of the form. -/
def fA (w : Fld X) : ℝ := ∑ i, ∑ x, ∑ μ, ∑ ν, if μ < ν then da w x μ ν i ^ 2 else 0
def fB (w : Fld X) : ℝ := ∑ i, ∑ x, ∑ μ : Fin 4, if corner x then pa w x μ i ^ 2 else 0
def fT (w : Fld X) : ℝ := ∑ i, ∑ x, ∑ μ : Fin 4, if tree (⟨x, μ⟩ : Link X) then w (⟨x, μ⟩, i) ^ 2 else 0

lemma form_parts (g : ℝ) (w : Fld X) : form g w w = fA w + g * fB w + fT w := by
  unfold form loc fA fB fT
  rw [sum_comm, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  simp only [sq]

/-- Links are sites with a direction. -/
def linkEq' (X : Type) : Link X ≃ X × Fin 4 := ⟨fun l => (l.site, l.dir), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- The square of the norm by sites. -/
lemma norm_parts (w : Fld X) : ∑ r, w r ^ 2 = ∑ i, ∑ x, ∑ μ : Fin 4, w (⟨x, μ⟩, i) ^ 2 := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← (linkEq' X).symm.sum_comp, Fintype.sum_prod_type]; rfl
lemma norm_split (w : Fld X) : ∑ r, w r ^ 2 = fT w + ∑ i, ∑ x, ∑ μ, cl w x μ i ^ 2 := by
  rw [norm_parts]
  unfold fT
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun μ _ => ?_
  unfold cl; split_ifs <;> simp

theorem low {g : ℝ} (g0 : 0 < g) (w : Fld X) : ∑ r, w r ^ 2 ≤ kap g * form g w w := by
  rw [norm_split, form_parts]
  have n1 : ∀ i : Fin 3, ∑ x, ∑ μ, cl w x μ i ^ 2 ≤ 766 * (2 * ∑ x, ∑ μ, ∑ ν, (if μ < ν then da w x μ ν i ^ 2 else 0) + ∑ x, ∑ μ : Fin 4, if corner x then pa w x μ i ^ 2 else 0) := fun i => by
    have h := hold2 (X := X) (δ := fun x μ => |cl w x μ i|) (P := fun x μ ν => |da w x μ ν i|) (R := fun x μ => |pa w x μ i|) (fun _ _ => abs_nonneg _) (fun _ _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
      (fun x μ ν => by rw [← abs_neg]; congr 1; unfold da; ring) (fun x μ t => by show |cl w x μ i| = 0; rw [cl, if_pos t, abs_zero])
      (fun x μ ν _ => by
        have e : cl w (Lattice4D.shift x ν) μ i = cl w x μ i + cl w (Lattice4D.shift x μ) ν i - cl w x ν i - da w x μ ν i := by unfold da; ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _))
      (fun x μ _ => by
        have e : cl w (Lattice4D.shift x μ) μ i = pa w x μ i - cl w x μ i := by unfold pa; ring
        rw [e]; exact (abs_sub _ _).trans_eq (add_comm _ _))
    simpa only [sq_abs] using h
  refine weigh g0 ?_ ?_ ?_ ?_
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  · unfold fA fB
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun i _ => n1 i

/-- The constant of the upper bound. -/
def cap (g : ℝ) : ℝ := 257 + 16 * g

theorem high {g : ℝ} (g0 : 0 < g) (w : Fld X) : form g w w ≤ cap g * ∑ r, w r ^ 2 := by
  rw [form_parts]
  set N := ∑ r, w r ^ 2 with hN
  have sp := norm_split w
  have t0 : 0 ≤ fT w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  have c0 : 0 ≤ ∑ i, ∑ x, ∑ μ, cl w x μ i ^ 2 := by positivity
  have N0 : 0 ≤ N := by positivity
  -- one direction, moved or not
  have one : ∀ μ, ∑ i, ∑ x, cl w x μ i ^ 2 ≤ N := fun μ => by
    refine le_trans ?_ (by rw [hN, sp]; linarith : ∑ i, ∑ x, ∑ μ, cl w x μ i ^ 2 ≤ N)
    exact sum_le_sum fun i _ => sum_le_sum fun x _ => single_le_sum (f := fun μ => cl w x μ i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ μ)
  have mv : ∀ κ μ, ∑ i, ∑ x, cl w (Lattice4D.shift x κ) μ i ^ 2 ≤ N := fun κ μ => by
    have : ∑ i, ∑ x, cl w (Lattice4D.shift x κ) μ i ^ 2 = ∑ i, ∑ x, cl w x μ i ^ 2 := sum_congr rfl fun i _ => (sh (X := X) κ).sum_comp fun x => cl w x μ i ^ 2
    rw [this]; exact one μ
  have a1 : fA w ≤ 256 * N := by
    have r : fA w ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ i, ∑ x, 4 * (cl w x μ i ^ 2 + cl w (Lattice4D.shift x μ) ν i ^ 2 + cl w (Lattice4D.shift x ν) μ i ^ 2 + cl w x ν i ^ 2) := by
      have e : fA w = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ i, ∑ x, if μ < ν then da w x μ ν i ^ 2 else 0 := by
        unfold fA
        have : ∀ i, ∑ x, ∑ μ, ∑ ν, (if μ < ν then da w x μ ν i ^ 2 else 0) = ∑ μ, ∑ ν, ∑ x, if μ < ν then da w x μ ν i ^ 2 else 0 := fun i => by
          rw [sum_comm]; exact sum_congr rfl fun μ _ => sum_comm
        simp only [this]
        rw [sum_comm]; exact sum_congr rfl fun μ _ => sum_comm
      rw [e]
      refine sum_le_sum fun μ _ => sum_le_sum fun ν _ => sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
      split_ifs
      · unfold da
        nlinarith [sq_nonneg (cl w x μ i - cl w (Lattice4D.shift x μ) ν i), sq_nonneg (cl w x μ i + cl w (Lattice4D.shift x ν) μ i), sq_nonneg (cl w x μ i + cl w x ν i), sq_nonneg (cl w (Lattice4D.shift x μ) ν i + cl w (Lattice4D.shift x ν) μ i), sq_nonneg (cl w (Lattice4D.shift x μ) ν i + cl w x ν i), sq_nonneg (cl w (Lattice4D.shift x ν) μ i - cl w x ν i)]
      · positivity
    refine r.trans ?_
    have q : ∀ μ ν : Fin 4, ∑ i, ∑ x, 4 * (cl w x μ i ^ 2 + cl w (Lattice4D.shift x μ) ν i ^ 2 + cl w (Lattice4D.shift x ν) μ i ^ 2 + cl w x ν i ^ 2) ≤ 16 * N := fun μ ν => by
      simp only [← mul_sum, sum_add_distrib]
      linarith [one μ, one ν, mv μ ν, mv ν μ]
    refine (sum_le_sum fun μ _ => sum_le_sum fun ν _ => q μ ν).trans_eq ?_
    simp; ring
  have b1 : fB w ≤ 16 * N := by
    have r : fB w ≤ ∑ μ : Fin 4, ∑ i, ∑ x, 2 * (cl w x μ i ^ 2 + cl w (Lattice4D.shift x μ) μ i ^ 2) := by
      have e : fB w = ∑ μ : Fin 4, ∑ i, ∑ x, if corner x then pa w x μ i ^ 2 else 0 := by
        unfold fB
        rw [sum_comm (s := univ (α := Fin 4))]; exact sum_congr rfl fun i _ => sum_comm
      rw [e]
      refine sum_le_sum fun μ _ => sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
      split_ifs
      · unfold pa; nlinarith [sq_nonneg (cl w x μ i - cl w (Lattice4D.shift x μ) μ i)]
      · positivity
    refine r.trans ?_
    have q : ∀ μ : Fin 4, ∑ i, ∑ x, 2 * (cl w x μ i ^ 2 + cl w (Lattice4D.shift x μ) μ i ^ 2) ≤ 4 * N := fun μ => by
      simp only [← mul_sum, sum_add_distrib]
      linarith [one μ, mv μ μ]
    refine (sum_le_sum fun μ _ => q μ).trans_eq ?_
    simp; ring
  have t1 : fT w ≤ N := by rw [hN, sp]; linarith
  unfold cap
  nlinarith

lemma op_low {g : ℝ} (g0 : 0 < g) (w : Sp (Link X × Fin 3)) : (kap g)⁻¹ * ‖w‖ ^ 2 ≤ ⟪op g w, w⟫ := by
  rw [op_inner, EuclideanSpace.real_norm_sq_eq, inv_mul_le_iff₀ (kap_pos g0)]; exact low g0 _

lemma op_high {g : ℝ} (g0 : 0 < g) (w : Sp (Link X × Fin 3)) : ⟪op g w, w⟫ ≤ cap g * ‖w‖ ^ 2 := by
  rw [op_inner, EuclideanSpace.real_norm_sq_eq]; exact high g0 _

/-! ## Maps between lattices -/
section Maps
variable {Y : Type} [Lattice4D Y] [Chess Y]

/-- The map on links. -/
def lk (φ : X → Y) (r : Link X × Fin 3) : Link Y × Fin 3 := (⟨φ r.1.site, r.1.dir⟩, r.2)

lemma loc_map {φ : X → Y} (hs : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) μ) (ho : ∀ x μ, odd (φ x) μ = odd x μ) (g : ℝ) (x : X) (w u : Fld Y) :
    loc g x (fun r => w (lk φ r)) (fun r => u (lk φ r)) = loc g (φ x) w u := by
  have t : ∀ x μ, tree (⟨φ x, μ⟩ : Link Y) ↔ tree (⟨x, μ⟩ : Link X) := fun x μ => by unfold tree; simp only [ho]
  have c : corner (φ x) ↔ corner x := by unfold corner; simp only [ho]
  have k : ∀ (w : Fld Y) x μ i, cl (fun r => w (lk φ r)) x μ i = cl w (φ x) μ i := fun w x μ i => by unfold cl; simp only [t]; rfl
  unfold loc da pa
  simp only [k, hs, t, c]
  rfl
end Maps

/-! ## Twice the length -/
section Double
variable {Y : Type} [Lattice4D Y] [Chess Y] [Fintype Y] [DecidableEq Y]

/-- `Y` covers `X` twice. `σ` exchanges the two sheets and moves the time by `m`. -/
structure Cover (X Y : Type) [Lattice4D X] [Chess X] [Lattice4D Y] [Chess Y] (m : ℕ) where
  π : Y → X
  σ : Y → Y
  τ : Y → ZMod (2 * m)
  πs : ∀ y μ, π (Lattice4D.shift y μ) = Lattice4D.shift (π y) μ
  πo : ∀ y μ, odd (π y) μ = odd y μ
  σs : ∀ y μ, σ (Lattice4D.shift y μ) = Lattice4D.shift (σ y) μ
  σo : ∀ y μ, odd (σ y) μ = odd y μ
  σσ : ∀ y, σ (σ y) = y
  πσ : ∀ y, π (σ y) = π y
  ne : ∀ y, σ y ≠ y
  fib : ∀ y z, π y = π z → z = y ∨ z = σ y
  sur : Function.Surjective π
  τσ : ∀ y, τ (σ y) = τ y + m
  τs : ∀ y μ, τ (Lattice4D.shift y μ) = τ y ∨ τ (Lattice4D.shift y μ) = τ y + 1

variable {m : ℕ} (C : Cover X Y m)

lemma Cover.sum (f : X → ℝ) : ∑ y, f (C.π y) = 2 * ∑ x, f x := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := C.π) (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨y, rfl⟩ := C.sur x
  have e : univ.filter (fun z => C.π z = C.π y) = {y, C.σ y} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h; exact C.fib y z h.symm
    · rintro (h | h)
      · rw [h]
      · rw [h, C.πσ]
  rw [e, sum_pair (C.ne y).symm, C.πσ]; ring

lemma lk_sum (f : Link X × Fin 3 → ℝ) : ∑ r, f (lk C.π r) = 2 * ∑ r, f r := by
  have e : ∀ (Z : Type) [Fintype Z] (f : Link Z × Fin 3 → ℝ), ∑ r, f r = ∑ i, ∑ μ : Fin 4, ∑ z, f (⟨z, μ⟩, i) := fun Z _ f => by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← (linkEq' Z).symm.sum_comp, Fintype.sum_prod_type, sum_comm]; rfl
  rw [e Y, e X, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun μ _ => C.sum fun x => f (⟨x, μ⟩, i)

lemma form_pull (g : ℝ) (w u : Fld X) : form g (fun r => w (lk C.π r)) (fun r => u (lk C.π r)) = 2 * form g w u := by
  unfold form
  simp only [loc_map C.πs C.πo]
  exact C.sum fun x => loc g x w u

lemma form_swap (g : ℝ) (w u : Fld Y) : form g (fun r => w (lk C.σ r)) (fun r => u (lk C.σ r)) = form g w u := by
  unfold form
  simp only [loc_map C.σs C.σo]
  exact (Equiv.mk C.σ C.σ C.σσ C.σσ).sum_comp fun y => loc g y w u

lemma lk_inv (r : Link Y × Fin 3) : lk C.σ (lk C.σ r) = r := by unfold lk; simp only [C.σσ]

lemma lk_ne (r : Link Y × Fin 3) : lk C.σ r ≠ r := fun h => C.ne r.1.site (congrArg (fun q : Link Y × Fin 3 => q.1.site) h)

/-- A unit field on `X`, seen on `Y`. -/
lemma pull_single (r : Link Y × Fin 3) : (fun s => (Pi.single (lk C.π r) 1 : Fld X) (lk C.π s)) = Pi.single r 1 + Pi.single (lk C.σ r) 1 := by
  funext s
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases h1 : s = r
  · subst h1; rw [if_pos rfl, if_pos rfl, if_neg (lk_ne C s).symm, add_zero]
  · by_cases h2 : s = lk C.σ r
    · rw [if_neg h1, if_pos h2, zero_add, if_pos]
      rw [h2]; unfold lk; simp only [C.πσ]
    · rw [if_neg h1, if_neg h2, add_zero, if_neg]
      intro h
      obtain ⟨⟨y, μ⟩, i⟩ := r
      obtain ⟨⟨z, ν⟩, j⟩ := s
      simp only [lk, Prod.mk.injEq, Link.mk.injEq] at h
      obtain ⟨⟨a, b⟩, c⟩ := h
      subst b c
      rcases C.fib y z a.symm with q | q
      · exact h1 (by rw [q])
      · exact h2 (by rw [q]; rfl)

/-- The operator of `Y` on fields from `X`. -/
lemma op_pull (g : ℝ) (w : Sp (Link X × Fin 3)) : op g (WithLp.toLp 2 fun r => w.ofLp (lk C.π r)) = WithLp.toLp 2 fun r => (op g w).ofLp (lk C.π r) := by
  ext r
  rw [op_apply]
  show form g (fun r => w.ofLp (lk C.π r)) (Pi.single r 1) = form g w.ofLp (Pi.single (lk C.π r) 1)
  have a := form_pull C g w.ofLp (Pi.single (lk C.π r) 1)
  rw [pull_single] at a
  have b : form g (fun r => w.ofLp (lk C.π r)) (Pi.single r 1 + Pi.single (lk C.σ r) 1) = form g (fun r => w.ofLp (lk C.π r)) (Pi.single r 1) + form g (fun r => w.ofLp (lk C.π r)) (Pi.single (lk C.σ r) 1) :=
    (bil g (fun r => w.ofLp (lk C.π r))).map_add _ _
  have c : form g (fun r => w.ofLp (lk C.π r)) (Pi.single (lk C.σ r) 1) = form g (fun r => w.ofLp (lk C.π r)) (Pi.single r 1) := by
    rw [← form_swap C]
    congr 1
    · funext s; unfold lk; simp only [C.πσ]
    · funext s
      simp only [Pi.single_apply]
      refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
      rw [← lk_inv C s, h, lk_inv]
  rw [b, c] at a; linarith

/-- The times that `k` steps can reach. -/
def reach (t : ZMod (2 * m)) (k : ℕ) (s : ZMod (2 * m)) : Prop := ∃ z : ℤ, |z| ≤ k ∧ s = t + z

/-- **The operator moves the support by at most two steps.** -/
lemma spread (g : ℝ) {t : ZMod (2 * m)} {k : ℕ} {w : Sp (Link Y × Fin 3)} (h : ∀ r, ¬ reach t k (C.τ r.1.site) → w.ofLp r = 0) (r : Link Y × Fin 3) (hr : ¬ reach t (k + 2) (C.τ r.1.site)) : (op g w).ofLp r = 0 := by
  rw [op_apply]
  refine sum_eq_zero fun y _ => ?_
  have step : ∀ l : Link Y, near y l → ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ C.τ l.site = C.τ y + e := fun l hl => by
    rcases hl with q | ⟨μ, q⟩
    · exact ⟨0, Or.inl rfl, by rw [q]; simp⟩
    · rcases C.τs y μ with a | a
      · exact ⟨0, Or.inl rfl, by rw [q, a]; simp⟩
      · exact ⟨1, Or.inr rfl, by rw [q, a]; simp⟩
  by_cases n : near y r.1
  · refine loc_zero g y _ _ fun l i hl => h (l, i) fun ⟨z, hz, e⟩ => hr ?_
    obtain ⟨a, ha, ea⟩ := step r.1 n
    obtain ⟨b, hb, eb⟩ := step l hl
    refine ⟨z - b + a, ?_, ?_⟩
    · rw [abs_le] at hz ⊢
      push_cast at hz ⊢
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> constructor <;> linarith [hz.1, hz.2]
    · have e' : C.τ l.site = t + z := e
      rw [eb] at e'
      rw [ea]; push_cast; linear_combination e'
  · rw [loc_symm]
    refine loc_zero g y _ _ fun l i hl => ?_
    rw [Pi.single_apply, if_neg]
    rintro rfl
    exact n hl

include C in
/-- **Twice the length, twice the trace.** -/
theorem twice (g c : ℝ) {k : ℕ} (hk : 2 * k < m) : LinearMap.trace ℝ (Sp (Link Y × Fin 3)) ((1 - c • op g) ^ k) = 2 * LinearMap.trace ℝ (Sp (Link X × Fin 3)) ((1 - c • op g) ^ k) := by
  have tr : ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (T : Sp Z →ₗ[ℝ] Sp Z), LinearMap.trace ℝ (Sp Z) T = ∑ r, (T (WithLp.toLp 2 (Pi.single r 1))).ofLp r := fun Z _ _ T => by
    rw [LinearMap.trace_eq_sum_inner T (EuclideanSpace.basisFun Z ℝ)]
    refine sum_congr rfl fun r _ => ?_
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp
  rw [tr, tr, ← lk_sum C fun r => (((1 - c • op g) ^ k) (WithLp.toLp 2 (Pi.single r 1))).ofLp r]
  have pull : ∀ (j : ℕ) (w : Sp (Link X × Fin 3)), ((1 - c • op g) ^ j) (WithLp.toLp 2 fun r => w.ofLp (lk C.π r) : Sp (Link Y × Fin 3)) = WithLp.toLp 2 fun r => (((1 - c • op g) ^ j) w).ofLp (lk C.π r) := fun j => by
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
      congr 1
      show _ - c • op g _ = _
      rw [op_pull]; rfl
  have far : ∀ (j : ℕ) (r : Link Y × Fin 3) s, ¬ reach (C.τ r.1.site) (2 * j) (C.τ s.1.site) → (((1 - c • op g) ^ j) (WithLp.toLp 2 (Pi.single r 1))).ofLp s = 0 := fun j r => by
    induction j with
    | zero =>
      intro s hs
      show (Pi.single r 1 : Fld Y) s = 0
      rw [Pi.single_apply, if_neg]
      rintro rfl
      exact hs ⟨0, by simp, by simp⟩
    | succ j ih =>
      intro s hs
      rw [pow_succ', Module.End.mul_apply]
      show (((1 - c • op g) ^ j) _).ofLp s - c * (op g _).ofLp s = 0
      rw [ih s fun ⟨z, hz, e⟩ => hs ⟨z, hz.trans (by push_cast; linarith), e⟩, spread C g ih s hs]; ring
  refine sum_congr rfl fun r _ => ?_
  have a := congrArg (fun v : Sp (Link Y × Fin 3) => v.ofLp r) (pull k (WithLp.toLp 2 (Pi.single (lk C.π r) 1)))
  have p : (WithLp.toLp 2 fun s => (WithLp.toLp 2 (Pi.single (lk C.π r) 1) : Sp (Link X × Fin 3)).ofLp (lk C.π s) : Sp (Link Y × Fin 3)) = WithLp.toLp 2 (Pi.single r 1) + WithLp.toLp 2 (Pi.single (lk C.σ r) 1) :=
    congrArg (WithLp.toLp 2) (pull_single C r)
  rw [p, map_add] at a
  have z : (((1 - c • op g) ^ k) (WithLp.toLp 2 (Pi.single (lk C.σ r) 1) : Sp (Link Y × Fin 3))).ofLp r = 0 := by
    refine far k _ _ fun ⟨z, hz, e⟩ => ?_
    have e' : C.τ r.1.site = C.τ r.1.site + m + z := by
      have : C.τ (lk C.σ r).1.site = C.τ r.1.site + m := C.τσ _
      rw [this] at e; exact e
    have d : (((m : ℤ) + z : ℤ) : ZMod (2 * m)) = 0 := by push_cast; linear_combination -e'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at d
    obtain ⟨q, hq⟩ := d
    rw [abs_le] at hz
    push_cast at hz hq
    have k1 : (2 : ℤ) * k < m := by exact_mod_cast hk
    have : 0 < (m : ℤ) + z := by linarith [hz.1]
    have : (m : ℤ) + z < 2 * m := by linarith [hz.2]
    have q0 : 0 < q := by by_contra h; push Not at h; nlinarith
    nlinarith
  have a' : (((1 - c • op g) ^ k) (WithLp.toLp 2 (Pi.single r 1) : Sp (Link Y × Fin 3))).ofLp r + (((1 - c • op g) ^ k) (WithLp.toLp 2 (Pi.single (lk C.σ r) 1) : Sp (Link Y × Fin 3))).ofLp r = (((1 - c • op g) ^ k) (WithLp.toLp 2 (Pi.single (lk C.π r) 1) : Sp (Link X × Fin 3))).ofLp (lk C.π r) := a
  rw [z, add_zero] at a'
  exact a'

include C in
/-- **The Gaussian number of a long box is exponentially small.** -/
theorem gauss_small {g : ℝ} (g0 : 0 < g) {n : ℕ} (hn : 2 * n < m) :
    |2 * Real.log (gs (op (X := X) g)) - Real.log (gs (op (X := Y) g))| ≤ 2 * Fintype.card (Link X × Fin 3) * ((1 - (kap g)⁻¹ / cap g) ^ (n + 1) / ((kap g)⁻¹ / cap g)) := by
  have K0 := inv_pos.2 (kap_pos g0)
  have cards : Fintype.card (Link Y × Fin 3) = 2 * Fintype.card (Link X × Fin 3) := by
    have := lk_sum C fun _ => (1 : ℝ)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  have le : (kap g)⁻¹ ≤ cap g := by
    have : (1 : ℝ) ≤ kap g := by unfold kap; have : 0 < 1 / g := by positivity
                                 linarith
    have : (kap g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    unfold cap; linarith
  exact close (op_symm g) (op_symm g) K0 le (op_low g0) (op_high g0) (op_low g0) (op_high g0) cards fun k hk => twice C g _ (by omega)
end Double

end YMGap.Form
end
#print axioms YMGap.Form.gauss_small

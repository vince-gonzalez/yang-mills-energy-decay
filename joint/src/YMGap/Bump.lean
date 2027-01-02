import YMGap.Form

/-! # A coarse field in the quadratic form

Let the coarse links have a small field `v` and not zero. The quadratic form gets a linear term. Its minimum `en g v` is the energy of the coarse field at weak coupling. On a torus of twice the length the energy of the same field is exactly twice as large (`en_pull`). The energies of two fields that are far apart add, up to an error that falls exponentially with the distance and does not depend on the box (`aloof`). -/

set_option autoImplicit false
open Finset YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace YMGap.Form
open YMGap.Tree Chess YMGap.Gauss

variable {X : Type} [Lattice4D X] [Chess X]

/-- A field on the coarse links. The coarse link at the corner `x` in the direction `μ` has the value `v x μ`. Values at other sites are not used. -/
abbrev Crs (X : Type) := X → Fin 4 → Fin 3 → ℝ

lemma pa_add (w u : Fld X) (x : X) (μ : Fin 4) (i : Fin 3) : pa (w + u) x μ i = pa w x μ i + pa u x μ i := by unfold pa; rw [cl_add, cl_add]; ring
lemma pa_smul (r : ℝ) (w : Fld X) (x : X) (μ : Fin 4) (i : Fin 3) : pa (r • w) x μ i = r * pa w x μ i := by unfold pa; rw [cl_smul, cl_smul]; ring

/-- The coarse field against a fine field, at one site. -/
def cloc (v : Crs X) (u : Fld X) (x : X) : ℝ := ∑ μ : Fin 4, if corner x then ∑ i, v x μ i * pa u x μ i else 0

/-- The square of the coarse field at one site. -/
def vloc (v : Crs X) (x : X) : ℝ := ∑ μ : Fin 4, if corner x then ∑ i, v x μ i ^ 2 else 0

/-- The square of the field of the coarse links at one site. -/
def ploc (u : Fld X) (x : X) : ℝ := ∑ μ : Fin 4, if corner x then ∑ i, pa u x μ i ^ 2 else 0

variable [Fintype X] [DecidableEq X]

/-- The linear term. -/
def cr (g : ℝ) (v : Crs X) : Fld X →ₗ[ℝ] ℝ where
  toFun u := g * ∑ x, cloc v u x
  map_add' u u' := by
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold cloc
    rw [← sum_add_distrib]
    refine sum_congr rfl fun μ _ => ?_
    split_ifs
    · rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [pa_add]; ring
    · simp
  map_smul' r u := by
    show _ = r * (g * ∑ x, cloc v u x)
    rw [mul_left_comm, mul_sum (s := univ) (a := r)]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold cloc
    rw [mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [pa_smul]; ring
    · simp

lemma cr_apply (g : ℝ) (v : Crs X) (u : Fld X) : cr g v u = g * ∑ x, cloc v u x := rfl

/-- The constant term. -/
def nv (g : ℝ) (v : Crs X) : ℝ := g * ∑ x, vloc v x

lemma nv_nonneg {g : ℝ} (g0 : 0 < g) (v : Crs X) : 0 ≤ nv g v :=
  mul_nonneg g0.le (sum_nonneg fun x _ => sum_nonneg fun μ _ => by split_ifs <;> positivity)

/-- A linear function as a vector. -/
def vec (φ : Fld X →ₗ[ℝ] ℝ) : Sp (Link X × Fin 3) := WithLp.toLp 2 fun r => φ (Pi.single r 1)

lemma vec_inner (φ : Fld X →ₗ[ℝ] ℝ) (u : Sp (Link X × Fin 3)) : ⟪vec φ, u⟫ = φ u.ofLp := by
  have e : u.ofLp = ∑ r, u.ofLp r • (Pi.single r 1 : Fld X) := by
    funext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e, map_sum]
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul]; rfl

lemma op_inj {g : ℝ} (g0 : 0 < g) : Function.Injective (op (X := X) g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have a := op_low g0 w
  rw [hw, inner_zero_left] at a
  have k := inv_pos.2 (kap_pos g0)
  have : ‖w‖ ^ 2 = 0 := le_antisymm (by by_contra h; push Not at h; nlinarith [mul_pos k h]) (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The fine field that follows the coarse field. -/
def sol (g : ℝ) (v : Crs X) : Sp (Link X × Fin 3) := Function.invFun (op g) (vec (cr g v))

lemma op_sol {g : ℝ} (g0 : 0 < g) (v : Crs X) : op g (sol g v) = vec (cr g v) :=
  Function.rightInverse_invFun ((LinearMap.injective_iff_surjective).1 (op_inj g0)) _

lemma form_sol {g : ℝ} (g0 : 0 < g) (v : Crs X) (u : Fld X) : form g (sol g v).ofLp u = cr g v u := by
  have a := op_inner g (sol g v) (WithLp.toLp 2 u)
  rw [op_sol g0, vec_inner] at a; exact a.symm

lemma form_comm (g : ℝ) (w u : Fld X) : form g w u = form g u w := sum_congr rfl fun x _ => loc_symm g x w u

/-- The energy of a coarse field. -/
def en (g : ℝ) (v : Crs X) : ℝ := nv g v - cr g v (sol g v).ofLp

/-- Completing the square. -/
theorem square {g : ℝ} (g0 : 0 < g) (v : Crs X) (w : Fld X) : form g w w - 2 * cr g v w + nv g v = form g (w - (sol g v).ofLp) (w - (sol g v).ofLp) + en g v := by
  have e : form g (w - (sol g v).ofLp) (w - (sol g v).ofLp) = form g w w - form g w (sol g v).ofLp - (form g (sol g v).ofLp w - form g (sol g v).ofLp (sol g v).ofLp) := by
    show bil g (w - _) (w - _) = bil g w w - bil g w _ - (bil g _ w - bil g _ _)
    rw [map_sub (bil g), LinearMap.sub_apply, map_sub, map_sub]
  rw [e, form_comm g w (sol g v).ofLp, form_sol g0, form_sol g0]; unfold en; ring

/-- The form with the coarse field, as a sum of squares. -/
lemma full_form (g : ℝ) (v : Crs X) (w : Fld X) : form g w w - 2 * cr g v w + nv g v = form g w w - g * fB w + g * ∑ x, ∑ μ : Fin 4, if corner x then ∑ i, (pa w x μ i - v x μ i) ^ 2 else 0 := by
  have b : fB w = ∑ x, ploc w x := by
    unfold fB ploc
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun μ _ => ?_
    split_ifs <;> simp
  have a : ∑ x, (∑ μ : Fin 4, if corner x then ∑ i, (pa w x μ i - v x μ i) ^ 2 else 0) = ∑ x, ploc w x - 2 * ∑ x, cloc v w x + ∑ x, vloc v x := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold ploc cloc vloc
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun μ _ => ?_
    split_ifs
    · rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    · simp
  rw [a, b, cr_apply]; unfold nv; ring

/-! ## Twice the length -/
section Double
variable {Y : Type} [Lattice4D Y] [Chess Y] [Fintype Y] [DecidableEq Y] {m : ℕ} (C : Cover X Y m)

/-- The same coarse field on the longer torus. -/
def Cover.up (v : Crs X) : Crs Y := fun y => v (C.π y)

lemma pa_map {Z Y : Type} [Lattice4D Z] [Chess Z] [Lattice4D Y] [Chess Y] {φ : Z → Y} (hs : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) μ) (ho : ∀ x μ, odd (φ x) μ = odd x μ) (w : Fld Y) (x : Z) (μ : Fin 4) (i : Fin 3) :
    pa (fun r => w (lk φ r)) x μ i = pa w (φ x) μ i := by
  have t : ∀ x μ, tree (⟨φ x, μ⟩ : Link Y) ↔ tree (⟨x, μ⟩ : Link Z) := fun x μ => by unfold tree; simp only [ho]
  have k : ∀ x μ i, cl (fun r => w (lk φ r)) x μ i = cl w (φ x) μ i := fun x μ i => by unfold cl; simp only [t]; rfl
  unfold pa; rw [k, k, hs]

lemma corner_map {Z Y : Type} [Lattice4D Z] [Chess Z] [Lattice4D Y] [Chess Y] {φ : Z → Y} (ho : ∀ x μ, odd (φ x) μ = odd x μ) (x : Z) : corner (φ x) ↔ corner x := by unfold corner; simp only [ho]

lemma nv_up (g : ℝ) (v : Crs X) : nv g (C.up v) = 2 * nv g v := by
  unfold nv
  have e : ∀ y, vloc (C.up v) y = vloc v (C.π y) := fun y => by unfold vloc Cover.up; simp only [corner_map C.πo]
  simp only [e]; rw [C.sum]; ring

lemma cr_up (g : ℝ) (v u) : cr g (C.up v) (fun r => u (lk C.π r)) = 2 * cr g v u := by
  rw [cr_apply, cr_apply]
  have e : ∀ y, cloc (C.up v) (fun r => u (lk C.π r)) y = cloc v u (C.π y) := fun y => by unfold cloc Cover.up; simp only [corner_map C.πo, pa_map C.πs C.πo]
  simp only [e]; rw [C.sum]; ring

lemma cr_swap (g : ℝ) (v : Crs X) (u : Fld Y) : cr g (C.up v) (fun r => u (lk C.σ r)) = cr g (C.up v) u := by
  rw [cr_apply, cr_apply]
  have e : ∀ y, cloc (C.up v) (fun r => u (lk C.σ r)) y = cloc (C.up v) u (C.σ y) := fun y => by unfold cloc Cover.up; simp only [corner_map C.σo, pa_map C.σs C.σo, C.πσ]
  simp only [e]
  exact congrArg (g * ·) ((Equiv.mk C.σ C.σ C.σσ C.σσ).sum_comp fun y => cloc (C.up v) u y)

lemma cr_single (g : ℝ) (v : Crs X) (r : Link Y × Fin 3) : cr g (C.up v) (Pi.single r 1) = cr g v (Pi.single (lk C.π r) 1) := by
  have a := cr_up C g v (Pi.single (lk C.π r) 1)
  rw [pull_single, map_add] at a
  have c : cr g (C.up v) (Pi.single (lk C.σ r) 1) = cr g (C.up v) (Pi.single r 1) := by
    rw [← cr_swap C]
    congr 1
    funext s
    simp only [Pi.single_apply]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
    rw [← lk_inv C s, h, lk_inv]
  rw [c] at a; linarith

lemma sol_up {g : ℝ} (g0 : 0 < g) (v : Crs X) : sol g (C.up v) = WithLp.toLp 2 fun r => (sol g v).ofLp (lk C.π r) := by
  refine op_inj g0 ?_
  rw [op_sol g0, op_pull, op_sol g0]
  ext r
  exact cr_single C g v r

/-- **On a torus of twice the length the same coarse field has exactly twice the energy.** -/
theorem en_up {g : ℝ} (g0 : 0 < g) (v : Crs X) : en g (C.up v) = 2 * en g v := by
  unfold en
  rw [nv_up, sol_up C g0, cr_up]; ring
end Double

/-! ## Two fields that are far apart -/

lemma cr_sq {g : ℝ} (g0 : 0 < g) (v : Crs X) (u : Fld X) : cr g v u ^ 2 ≤ nv g v * form g u u := by
  have b : fB u = ∑ x, ∑ μ : Fin 4, ∑ i, if corner x then pa u x μ i ^ 2 else 0 := by
    unfold fB; rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
  have f : g * fB u ≤ form g u u := by
    rw [form_parts]
    have a0 : 0 ≤ fA u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
    have t0 : 0 ≤ fT u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith
  have k : (∑ x, cloc v u x) ^ 2 ≤ (∑ x, vloc v x) * fB u := by
    have e1 : ∑ x, cloc v u x = ∑ p : X × Fin 4 × Fin 3, (if corner p.1 then v p.1 p.2.1 p.2.2 else 0) * (if corner p.1 then pa u p.1 p.2.1 p.2.2 else 0) := by
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun μ _ => ?_
      split_ifs <;> simp
    have e2 : ∑ x, vloc v x = ∑ p : X × Fin 4 × Fin 3, (if corner p.1 then v p.1 p.2.1 p.2.2 else 0) ^ 2 := by
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun μ _ => ?_
      split_ifs <;> simp
    have e3 : fB u = ∑ p : X × Fin 4 × Fin 3, (if corner p.1 then pa u p.1 p.2.1 p.2.2 else 0) ^ 2 := by
      rw [b, Fintype.sum_prod_type]; refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun μ _ => ?_
      split_ifs <;> simp
    rw [e1, e2, e3]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have n0 := nv_nonneg g0 v
  rw [cr_apply]
  calc (g * ∑ x, cloc v u x) ^ 2 = g ^ 2 * (∑ x, cloc v u x) ^ 2 := by ring
    _ ≤ g ^ 2 * ((∑ x, vloc v x) * fB u) := mul_le_mul_of_nonneg_left k (by positivity)
    _ = nv g v * (g * fB u) := by unfold nv; ring
    _ ≤ nv g v * form g u u := mul_le_mul_of_nonneg_left f n0

lemma sol_form {g : ℝ} (g0 : 0 < g) (v : Crs X) : form g (sol g v).ofLp (sol g v).ofLp ≤ nv g v := by
  have a := cr_sq g0 v (sol g v).ofLp
  rw [← form_sol g0] at a
  have p : 0 ≤ form g (sol g v).ofLp (sol g v).ofLp := by
    have := low g0 (sol g v).ofLp
    have h0 : 0 ≤ ∑ r, (sol g v).ofLp r ^ 2 := by positivity
    by_contra h; push Not at h; nlinarith [mul_neg_of_pos_of_neg (kap_pos g0) h]
  rcases p.eq_or_lt with h | h
  · rw [← h]; exact nv_nonneg g0 v
  · nlinarith

/-- One step towards the solution. -/
def stp (g : ℝ) : Sp (Link X × Fin 3) →ₗ[ℝ] Sp (Link X × Fin 3) := 1 - (cap g)⁻¹ • op g

/-- The rate. -/
def rho (g : ℝ) : ℝ := 1 - (kap g)⁻¹ / cap g

lemma cap_pos {g : ℝ} (g0 : 0 < g) : 0 < cap g := by unfold cap; linarith

lemma stp_inner (g : ℝ) (u z : Sp (Link X × Fin 3)) : ⟪stp g u, z⟫ = ⟪u, z⟫ - (cap g)⁻¹ * ⟪op g u, z⟫ := by
  show ⟪u - (cap g)⁻¹ • op g u, z⟫ = _
  rw [inner_sub_left, real_inner_smul_left]

lemma stp_low {g : ℝ} (g0 : 0 < g) (u : Sp (Link X × Fin 3)) : 0 ≤ ⟪stp g u, u⟫ := by
  rw [stp_inner, real_inner_self_eq_norm_sq, sub_nonneg, inv_mul_le_iff₀ (cap_pos g0)]; exact op_high g0 u

lemma stp_high {g : ℝ} (g0 : 0 < g) (u : Sp (Link X × Fin 3)) : ⟪stp g u, u⟫ ≤ rho g * ‖u‖ ^ 2 := by
  rw [stp_inner, real_inner_self_eq_norm_sq]
  have a := mul_le_mul_of_nonneg_left (op_low g0 u) (inv_pos.2 (cap_pos g0)).le
  unfold rho; rw [div_eq_mul_inv]; nlinarith

lemma stp_symm (g : ℝ) (u z : Sp (Link X × Fin 3)) : ⟪stp g u, z⟫ = ⟪u, stp g z⟫ := by
  rw [real_inner_comm (stp g z) u, stp_inner, stp_inner, real_inner_comm z u, op_symm g u z, real_inner_comm (op g z) u]

lemma rho_nonneg {g : ℝ} (g0 : 0 < g) : 0 ≤ rho g := by
  have k : (kap g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have : 0 < 1 / g := by positivity
    unfold kap; linarith)
  have c := cap_pos g0
  unfold rho
  rw [sub_nonneg, div_le_one c]; unfold cap; linarith

/-- One step makes the norm smaller by the rate. -/
lemma stp_norm {g : ℝ} (g0 : 0 < g) (u : Sp (Link X × Fin 3)) : ‖stp g u‖ ≤ rho g * ‖u‖ := by
  set z := stp g u with hz
  -- Cauchy-Schwarz for the form of the step
  have cs : ⟪stp g u, z⟫ ^ 2 ≤ ⟪stp g u, u⟫ * ⟪stp g z, z⟫ := by
    have q : ∀ t : ℝ, 0 ≤ ⟪stp g z, z⟫ * (t * t) + 2 * ⟪stp g u, z⟫ * t + ⟪stp g u, u⟫ := fun t => by
      have := stp_low g0 (u + t • z)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right] at this
      have s : ⟪stp g z, u⟫ = ⟪stp g u, z⟫ := by rw [stp_symm, real_inner_comm]
      rw [s] at this; nlinarith
    have d := discrim_le_zero q
    unfold discrim at d; nlinarith
  rw [← hz, real_inner_self_eq_norm_sq] at cs
  have h1 := stp_high g0 u
  have h2 := stp_high g0 z
  have l1 := stp_low g0 u
  have l2 := stp_low g0 z
  have r0 := rho_nonneg g0
  by_cases n : ‖z‖ = 0
  · rw [n]; positivity
  · have n0 : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm n)
    have a : (‖z‖ ^ 2) ^ 2 ≤ (rho g * ‖u‖ ^ 2) * (rho g * ‖z‖ ^ 2) := cs.trans (mul_le_mul h1 h2 l2 (by positivity))
    have b : ‖z‖ ^ 2 ≤ (rho g * ‖u‖) ^ 2 := by
      have : ‖z‖ ^ 2 * ‖z‖ ^ 2 ≤ (rho g * ‖u‖) ^ 2 * ‖z‖ ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    exact (pow_le_pow_iff_left₀ n0.le (by positivity) two_ne_zero).1 b

lemma stp_pow {g : ℝ} (g0 : 0 < g) (k : ℕ) (u : Sp (Link X × Fin 3)) : ‖(stp g ^ k) u‖ ≤ rho g ^ k * ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
    exact (stp_norm g0 _).trans (mul_le_mul_of_nonneg_left ih (rho_nonneg g0))

/-- The times at distance at most `k` from a set of times. -/
def nearby {n : ℕ} (A : Set (ZMod n)) (k : ℕ) (s : ZMod n) : Prop := ∃ t ∈ A, ∃ z : ℤ, |z| ≤ k ∧ s = t + z

section Time
variable {n : ℕ} {τ : X → ZMod n} (ht : ∀ x μ, τ (Lattice4D.shift x μ) = τ x ∨ τ (Lattice4D.shift x μ) = τ x + 1)
include ht

lemma near_time {y : X} {l : Link X} (hl : near y l) : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ τ l.site = τ y + e := by
  rcases hl with q | ⟨μ, q⟩
  · exact ⟨0, Or.inl rfl, by rw [q]; simp⟩
  · rcases ht y μ with a | a
    · exact ⟨0, Or.inl rfl, by rw [q, a]; simp⟩
    · exact ⟨1, Or.inr rfl, by rw [q, a]; simp⟩

lemma spread_set (g : ℝ) {A : Set (ZMod n)} {k : ℕ} {w : Sp (Link X × Fin 3)} (h : ∀ r, ¬ nearby A k (τ r.1.site) → w.ofLp r = 0) (r : Link X × Fin 3) (hr : ¬ nearby A (k + 1) (τ r.1.site)) : (op g w).ofLp r = 0 := by
  rw [op_apply]
  refine sum_eq_zero fun y _ => ?_
  by_cases m : near y r.1
  · refine loc_zero g y _ _ fun l i hl => h (l, i) fun ⟨t, tA, z, hz, e⟩ => hr ?_
    obtain ⟨a, ha, ea⟩ := near_time ht m
    obtain ⟨b, hb, eb⟩ := near_time ht hl
    refine ⟨t, tA, z - b + a, ?_, ?_⟩
    · rw [abs_le] at hz ⊢
      push_cast at hz ⊢
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> constructor <;> linarith [hz.1, hz.2]
    · have e' : τ l.site = t + z := e
      rw [eb] at e'
      rw [ea]; push_cast; linear_combination e'
  · rw [loc_symm]
    refine loc_zero g y _ _ fun l i hl => ?_
    rw [Pi.single_apply, if_neg]
    rintro rfl
    exact m hl

lemma spread_stp (g : ℝ) {A : Set (ZMod n)} {w : Sp (Link X × Fin 3)} (h : ∀ r, ¬ nearby A 1 (τ r.1.site) → w.ofLp r = 0) (k : ℕ) : ∀ r, ¬ nearby A (k + 1) (τ r.1.site) → ((stp g ^ k) w).ofLp r = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro r hr
    rw [pow_succ', Module.End.mul_apply]
    show ((stp g ^ k) w).ofLp r - (cap g)⁻¹ * (op g _).ofLp r = 0
    rw [ih r fun ⟨t, tA, z, hz, e⟩ => hr ⟨t, tA, z, hz.trans (by push_cast; linarith), e⟩, spread_set ht g ih r hr]; ring

/-- The linear term of a coarse field reads the fine field near the coarse field only. -/
lemma cr_zero (g : ℝ) (v : Crs X) (u : Fld X) (h : ∀ x, corner x → v x ≠ 0 → ∀ l i, near x l → u (l, i) = 0) : cr g v u = 0 := by
  rw [cr_apply, sum_eq_zero, mul_zero]
  intro x _
  refine sum_eq_zero fun μ _ => ?_
  split_ifs with q
  · by_cases z : v x = 0
    · simp [z]
    · have a : ∀ μ i, cl u x μ i = 0 := fun μ i => by
        unfold cl; split_ifs
        · rfl
        · exact h x q z _ i (Or.inl rfl)
      have b : ∀ κ μ i, cl u (Lattice4D.shift x κ) μ i = 0 := fun κ μ i => by
        unfold cl; split_ifs
        · rfl
        · exact h x q z _ i (Or.inr ⟨κ, rfl⟩)
      unfold pa; simp [a, b]
  · rfl

/-- The energies of two coarse fields differ from the energy of the sum by the cross term. -/
lemma en_add {g : ℝ} (g0 : 0 < g) (v v' : Crs X) (dis : ∀ x, corner x → v x = 0 ∨ v' x = 0) : en g (v + v') - en g v - en g v' = -2 * cr g v (sol g v').ofLp := by
  have c : cr g (v + v') = cr g v + cr g v' := by
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.add_apply, cr_apply, cr_apply, cr_apply, ← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold cloc
    rw [← sum_add_distrib]
    refine sum_congr rfl fun μ _ => ?_
    split_ifs
    · rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    · simp
  have s : sol g (v + v') = sol g v + sol g v' := by
    refine op_inj g0 ?_
    rw [map_add, op_sol g0, op_sol g0, op_sol g0, c]; rfl
  have q : nv g (v + v') = nv g v + nv g v' := by
    unfold nv
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold vloc
    rw [← sum_add_distrib]
    refine sum_congr rfl fun μ _ => ?_
    split_ifs with h
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases dis x h with z | z <;> simp [z]
    · simp
  have y : cr g v' (sol g v).ofLp = cr g v (sol g v').ofLp := by rw [← form_sol g0, ← form_sol g0, form_comm]
  unfold en
  rw [q, s, c]
  show nv g v + nv g v' - (cr g v ((sol g v).ofLp + (sol g v').ofLp) + cr g v' ((sol g v).ofLp + (sol g v').ofLp)) - _ - _ = _
  rw [map_add, map_add, y]; ring

/-- **Two coarse fields that are far apart do not interact.** Let the times of `v` and `v'` differ by more than `k + 1`. Then their energies add up to an error that is exponentially small in `k`. The rate and the constant do not depend on the box. -/
theorem aloof {g : ℝ} (g0 : 0 < g) (v v' : Crs X) {k : ℕ} (sep : ∀ x y, corner x → corner y → v x ≠ 0 → v' y ≠ 0 → ∀ z : ℤ, |z| ≤ k + 1 → τ x ≠ τ y + z) :
    |en g (v + v') - en g v - en g v'| ≤ 2 * (√(kap g * cap g) * rho g ^ k) * (√(nv g v) * √(nv g v')) := by
  have dis : ∀ x, corner x → v x = 0 ∨ v' x = 0 := fun x hx => by
    by_contra h; push Not at h
    exact sep x x hx hx h.1 h.2 0 (by simp; positivity) (by simp)
  rw [en_add ht g0 v v' dis]
  set s := sol g v' with hs
  set A : Set (ZMod n) := {t | ∃ y, corner y ∧ v' y ≠ 0 ∧ t = τ y} with hA
  -- the source sits near `v'`
  have src : ∀ r, ¬ nearby A 1 (τ r.1.site) → (vec (cr g v')).ofLp r = 0 := fun r hr => by
    refine cr_zero ht g v' _ fun x hx vx l i hl => ?_
    rw [Pi.single_apply, if_neg]
    rintro rfl
    obtain ⟨e, he, ee⟩ := near_time ht hl
    exact hr ⟨τ x, ⟨x, hx, vx, rfl⟩, e, by rcases he with rfl | rfl <;> simp, ee⟩
  -- one step: `s = C⁻¹ b + M s`
  have one : ∀ j, (stp g ^ j) s = (cap g)⁻¹ • (stp g ^ j) (vec (cr g v')) + (stp g ^ (j + 1)) s := fun j => by
    rw [pow_succ, Module.End.mul_apply, ← map_smul, ← map_add]
    congr 1
    show s = _ + (s - (cap g)⁻¹ • op g s)
    rw [hs, op_sol g0]; abel
  have zero : ∀ j < k, cr g v ((stp g ^ j) (vec (cr g v'))).ofLp = 0 := fun j hj => by
    refine cr_zero ht g v _ fun x hx vx l i hl => spread_stp ht g src j (l, i) fun ⟨t, ⟨y, hy, vy, et⟩, z, hz, e⟩ => ?_
    obtain ⟨a, ha, ea⟩ := near_time ht hl
    refine sep x y hx hy vx vy (z - a) ?_ ?_
    · rw [abs_le] at hz ⊢
      push_cast at hz
      have : (j : ℤ) + 1 ≤ k := by exact_mod_cast hj
      rcases ha with rfl | rfl <;> constructor <;> linarith [hz.1, hz.2]
    · have e' : τ l.site = t + z := e
      rw [ea, et] at e'; push_cast; linear_combination e'
  have red : ∀ j ≤ k, cr g v s.ofLp = cr g v ((stp g ^ j) s).ofLp := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [ih (by omega), one j]
      show cr g v ((cap g)⁻¹ • ((stp g ^ j) (vec (cr g v'))).ofLp + ((stp g ^ (j + 1)) s).ofLp) = _
      rw [map_add, map_smul, zero j (by omega), smul_zero, zero_add]
  set u := (stp g ^ k) s with hu
  have c0 := cap_pos g0
  have k0 := kap_pos g0
  have r0 := rho_nonneg g0
  have n1 := nv_nonneg g0 v
  have n2 := nv_nonneg g0 v'
  have b1 : cr g v u.ofLp ^ 2 ≤ nv g v * (cap g * ‖u‖ ^ 2) := by
    refine (cr_sq g0 v _).trans (mul_le_mul_of_nonneg_left ?_ n1)
    rw [EuclideanSpace.real_norm_sq_eq]; exact high g0 _
  have b2 : ‖s‖ ^ 2 ≤ kap g * nv g v' := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact (low g0 _).trans (mul_le_mul_of_nonneg_left (sol_form g0 v') k0.le)
  have b3 : ‖u‖ ^ 2 ≤ (rho g ^ k) ^ 2 * (kap g * nv g v') := by
    have a := pow_le_pow_left₀ (norm_nonneg _) (stp_pow g0 k s) 2
    rw [mul_pow] at a
    exact a.trans (mul_le_mul_of_nonneg_left b2 (by positivity))
  have b4 : cr g v u.ofLp ^ 2 ≤ (√(kap g * cap g) * rho g ^ k * (√(nv g v) * √(nv g v'))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt n1, Real.sq_sqrt n2]
    refine b1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b3 c0.le) n1).trans_eq ?_)
    ring
  have b5 := abs_le_of_sq_le_sq b4 (by positivity)
  rw [red k le_rfl, abs_mul]
  have : |(-2 : ℝ)| = 2 := by norm_num
  rw [this]
  linarith
end Time

end YMGap.Form
end
#print axioms YMGap.Form.en_up
#print axioms YMGap.Form.aloof

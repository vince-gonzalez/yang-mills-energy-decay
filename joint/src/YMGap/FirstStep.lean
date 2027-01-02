import YMGap.Frozen
import YMGap.Template

/-! # The constant of the first block step

The constant per site of a block step is the logarithm of the blocked weight at the identity, divided by the number of coarse sites. For the rule `straight` with side 2 this weight is the frozen partition function up to a factor per link (`blocked_one`). So if one frozen box passes, the constants of two cubes differ by at most `30 exp(-n / (200 L))`, where `n` is the number of coarse sites per side (`constant_local`). This is the estimate that `Seam.seam` needs, for the first step. -/

set_option autoImplicit false
open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
noncomputable section
set_option maxHeartbeats 1000000
namespace YMGap.Frozen
open YMGap.Template

variable {d : ℕ} {G : UGroup d}

variable (G) in
/-- The block rule: two fine links in a row make a coarse link, up to a noise with the price `γ (1 - Re tr v / d)`. -/
def rule (γ : ℝ) : Rule G := straight G 2 two_pos (fun v => γ * tt v) (continuous_const.mul tt_cont)

/-- Links are sites with a direction. -/
def linkEq (X : Type) : Link X ≃ X × Fin 4 where
  toFun l := (l.site, l.dir)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {c : Fin 4 → ℕ} [∀ μ, NeZero (c μ)]

/-- The corner of a block in the box with twice the sides. -/
def cor (x : QTorus c) : QTorus (fun μ => c μ * 2) := fun μ => (((x μ).val * 2 : ℕ) : ZMod (c μ * 2))

lemma cor_val (x : QTorus c) (μ : Fin 4) : (cor x μ).val = (x μ).val * 2 := ZMod.val_cast_of_lt (show (x μ).val * 2 < c μ * 2 by have := ZMod.val_lt (x μ); omega)

instance two_ne : ∀ μ, NeZero ((fun μ => c μ * 2) μ) := fun μ => ⟨Nat.mul_ne_zero (NeZero.ne (c μ)) two_ne_zero⟩

lemma sum_cor (f : QTorus (fun μ => c μ * 2) → ℝ) : ∑ x, (if corners (fun μ => c μ * 2) x then f x else 0) = ∑ x : QTorus c, f (cor x) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ => cor x) (fun x _ => ?_) (fun x _ y _ h => ?_) (fun y hy => ?_) fun _ _ => rfl
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun μ => ?_⟩
    unfold ev; rw [cor_val]; omega
  · funext μ
    have := congrArg ZMod.val (congrFun h μ)
    rw [cor_val, cor_val] at this
    exact ZMod.val_injective _ (by omega)
  · have e := (Finset.mem_filter.1 hy).2
    refine ⟨fun μ => (((y μ).val / 2 : ℕ) : ZMod (c μ)), Finset.mem_univ _, funext fun μ => ZMod.val_injective _ ?_⟩
    have l : (y μ).val < c μ * 2 := ZMod.val_lt (y μ)
    have ev' : (y μ).val % 2 = 0 := e μ
    rw [cor_val, ZMod.val_cast_of_lt (by omega)]
    omega

omit [∀ μ, NeZero (c μ)] in
lemma two_links (γ : ℝ) (U : GaugeConfig G (QTorus (fun μ => c μ * 2))) (t : (rule G γ).Choices c) (l : Link (QTorus c)) :
    (rule G γ).coarse U t l = U ⟨cor l.site, l.dir⟩ * U ⟨Lattice4D.shift (cor l.site) l.dir, l.dir⟩ := by
  have a : lift (cor l.site) U ((Pi.single l.dir ((0 : ℕ) : ℤ) : Fin 4 → ℤ), l.dir) = U ⟨cor l.site, l.dir⟩ := by
    unfold lift; congr 2; funext μ; simp
  have b : lift (cor l.site) U ((Pi.single l.dir ((1 : ℕ) : ℤ) : Fin 4 → ℤ), l.dir) = U ⟨Lattice4D.shift (cor l.site) l.dir, l.dir⟩ := by
    unfold lift; congr 2; funext μ
    rw [shift_qtorus]
    simp only [qshift, Pi.single_apply]
    split_ifs <;> simp
  show ((List.range 2).map fun (i : ℕ) => lift (cor l.site) U ((Pi.single l.dir (i : ℤ) : Fin 4 → ℤ), l.dir)).prod = _
  rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, a, b]

/-- **The blocked weight at the identity is the frozen partition function**, up to one factor per coarse link. -/
theorem blocked_one (β γ : ℝ) : blocked β [rule G γ] c (fun _ => 1) = ((rule G γ).norm)⁻¹ ^ Fintype.card (Link (QTorus c)) * Fq G β γ (fun μ => c μ * 2) := by
  rw [Fq_eq]
  show ∫ U : GaugeConfig G (QTorus (fun μ => c μ * 2)), (rule G γ).density U (fun _ => 1) * boltz β U ∂(haarConfigG G (Site := QTorus (fun μ => c μ * 2))) = _
  unfold frz
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have den : (rule G γ).density U (fun _ : Link (QTorus c) => 1) = ((rule G γ).norm)⁻¹ ^ Fintype.card (Link (QTorus c)) * Real.exp (-(γ * pin (corners fun μ => c μ * 2) U)) := by
    have n : ∀ t : (rule G γ).Choices c, (rule G γ).noise ((rule G γ).coarse U t) (fun _ => 1) = ((rule G γ).norm)⁻¹ ^ Fintype.card (Link (QTorus c)) * Real.exp (-(γ * pin (corners fun μ => c μ * 2) U)) := fun t => by
      unfold Rule.noise
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
      congr 2
      have p : ∀ l : Link (QTorus c), -(rule G γ).price ((1 : G.carrier) * ((rule G γ).coarse U t l)⁻¹) = -(γ * tt (U ⟨cor l.site, l.dir⟩ * U ⟨Lattice4D.shift (cor l.site) l.dir, l.dir⟩)) := fun l => by
        rw [two_links, one_mul]
        show -(γ * tt (_)⁻¹) = _
        rw [tt_inv]
      simp only [p]
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      congr 2
      unfold pin
      rw [← (linkEq (QTorus c)).symm.sum_comp, Fintype.sum_prod_type]
      have q : ∀ x : QTorus (fun μ => c μ * 2), ∑ μ : Fin 4, (if corners (fun μ => c μ * 2) x then tt (U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, μ⟩) else 0) =
          if corners (fun μ => c μ * 2) x then ∑ μ : Fin 4, tt (U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, μ⟩) else 0 := fun x => by split_ifs <;> simp
      simp only [q]
      rw [sum_cor]
      rfl
    unfold Rule.density
    simp only [n]
    rw [← Finset.sum_mul]
    have cs := (rule G γ).chance_sum (c := c) U
    exact (congrArg (· * (((rule G γ).norm)⁻¹ ^ Fintype.card (Link (QTorus c)) * Real.exp (-(γ * pin (corners fun μ => c μ * 2) U)))) cs).trans (one_mul _)
  show (rule G γ).density U (fun _ => 1) * boltz β U = _
  rw [den, mul_assoc]

/-- Four equal sides. -/
abbrev quad (n : ℕ) : Fin 4 → ℕ := fun _ => n

lemma quad_card (n : ℕ) [NeZero n] : Fintype.card (Link (QTorus (quad n))) = n ^ 4 * 4 := by
  rw [Fintype.card_congr (linkEq _), Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  simp [ZMod.card]

/-- The constant per coarse site of the first step in the cube with `n` coarse sites per side: the logarithm of the blocked weight at the identity, per site. -/
def const (G : UGroup d) (β γ : ℝ) (n : ℕ) [NeZero n] : ℝ := Real.log (blocked β [rule G γ] (quad n) fun _ => 1) / (n : ℝ) ^ 4

lemma const_eq (β γ : ℝ) {S : ℕ} [NeZero (S * 2)] (hS : 2 ≤ S) : const G β γ (S * 2) * ((S * 2 : ℕ) : ℝ) ^ 4 = ((S * 2 : ℕ) : ℝ) ^ 4 * 4 * Real.log ((rule G γ).norm)⁻¹ + Real.log (Zf G β γ S S S S) := by
  have z : Zf G β γ S S S S = Fq G β γ (fun μ => quad (S * 2) μ * 2) := congrArg (Fq G β γ) (by funext μ; fin_cases μ <;> rfl)
  have zp : 0 < Zf G β γ S S S S := ((symSpec β γ).spec S S S hS hS hS).pos hS
  have n0 : ((S * 2 : ℕ) : ℝ) ^ 4 ≠ 0 := by have : ((S * 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (S * 2)
                                            positivity
  have b := (rule G γ).norm_pos
  unfold const
  rw [div_mul_cancel₀ _ n0, blocked_one, ← z, Real.log_mul (pow_ne_zero _ (inv_pos.2 b).ne') zp.ne', Real.log_pow, quad_card]
  push_cast; ring

/-- **The cost of the first step is the number of the frozen cubes**, exactly. -/
theorem step_cost (β γ : ℝ) {S : ℕ} [NeZero (S * 2)] [NeZero (2 * S * 2)] (hS : 2 ≤ S) :
    16 * ((S * 2 : ℕ) : ℝ) ^ 4 * (const G β γ (S * 2) - const G β γ (2 * S * 2)) = Cube.cube (Zf G β γ) S := by
  have a := const_eq (G := G) β γ hS
  have b := const_eq (G := G) β γ (S := 2 * S) (by omega)
  have e : ((2 * S * 2 : ℕ) : ℝ) ^ 4 = 16 * ((S * 2 : ℕ) : ℝ) ^ 4 := by push_cast; ring
  rw [e] at b
  unfold Cube.cube
  linear_combination 16 * a - b

/-- **The Local Step Theorem.** Let one frozen box pass, with side `L ≥ 256`. Then for every `S ≥ 2 L` the constants per site of the first block step in the cubes with `n = 2 S` and `2 n` coarse sites per side differ by at most `30 exp(-n / (200 L))`, and the whole cost `16 n ^ 4 (v_n - v_2n)` has the same bound and is not negative. -/
theorem constant_local (β γ : ℝ) {L : ℕ} (hL : 256 ≤ L) (pass : Syl.A4 (Zf G β γ) L (2 * L) (2 * L) (2 * L) ≤ 0.058) {S : ℕ} (hS : 2 * L ≤ S) [NeZero (S * 2)] [NeZero (2 * S * 2)] :
    0 ≤ 16 * ((S * 2 : ℕ) : ℝ) ^ 4 * (const G β γ (S * 2) - const G β γ (2 * S * 2)) ∧
    16 * ((S * 2 : ℕ) : ℝ) ^ 4 * (const G β γ (S * 2) - const G β γ (2 * S * 2)) ≤ 30 * Real.exp (-(((S * 2 : ℕ) : ℝ) / (200 * L))) ∧
    |const G β γ (S * 2) - const G β γ (2 * S * 2)| ≤ 30 * Real.exp (-(((S * 2 : ℕ) : ℝ) / (200 * L))) := by
  have h := local_step (G := G) β γ hL pass hS
  have e : ((S * 2 : ℕ) : ℝ) / (200 * L) = (S : ℝ) / (100 * L) := by push_cast; rw [show (200 : ℝ) * L = 100 * L * 2 by ring, mul_div_mul_right _ _ two_ne_zero]
  rw [← step_cost β γ (by omega : 2 ≤ S), ← e] at h
  refine ⟨h.1, h.2, ?_⟩
  have n1 : (1 : ℝ) ≤ ((S * 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ S * 2)
  have f : 1 ≤ 16 * ((S * 2 : ℕ) : ℝ) ^ 4 := by nlinarith [one_le_pow₀ n1 (n := 4)]
  set D := const G β γ (S * 2) - const G β γ (2 * S * 2)
  have D0 : 0 ≤ D := by
    by_contra q
    have := mul_neg_of_pos_of_neg (by linarith : 0 < 16 * ((S * 2 : ℕ) : ℝ) ^ 4) (not_le.1 q)
    linarith [h.1]
  rw [abs_of_nonneg D0]
  exact (le_mul_of_one_le_left D0 f).trans h.2

end YMGap.Frozen
end
#print axioms YMGap.Frozen.blocked_one
#print axioms YMGap.Frozen.step_cost
#print axioms YMGap.Frozen.constant_local

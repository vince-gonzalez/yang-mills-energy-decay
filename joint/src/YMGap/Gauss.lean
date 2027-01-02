import Mathlib

/-! # Gaussian integrals that do not feel the size of the box

`T` is a symmetric operator on `ℝ^ι` with `c ≤ T ≤ C`, and `gs T` is the integral of `exp(-⟪T u, u⟫ / 2)`. Its logarithm is a sum over the eigenvalues. The logarithm of a number between `c` and `C` is a polynomial of degree `n` up to an error that falls exponentially in `n`. So if the traces of the first `n` powers of `T'` are twice those of `T`, then `2 log gs T - log gs T'` is exponentially small in `n` (`close`). On a torus these traces count closed walks, and short walks do not see the size. -/

set_option autoImplicit false
open MeasureTheory Finset
open scoped RealInnerProductSpace
noncomputable section
namespace YMGap.Gauss

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Sp (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι

/-- The Gaussian integral of a quadratic form. -/
def gs (T : Sp ι →ₗ[ℝ] Sp ι) : ℝ := ∫ u : Sp ι, Real.exp (-(⟪T u, u⟫ / 2))

lemma card_dim : Module.finrank ℝ (Sp ι) = Fintype.card ι := finrank_euclideanSpace

variable {T : Sp ι →ₗ[ℝ] Sp ι} (hT : T.IsSymmetric) {c C : ℝ}

/-- The eigenvalues. -/
def ev (i : Fin (Fintype.card ι)) : ℝ := hT.eigenvalues card_dim i

lemma ev_apply (i : Fin (Fintype.card ι)) : T (hT.eigenvectorBasis card_dim i) = ev hT i • hT.eigenvectorBasis card_dim i := hT.apply_eigenvectorBasis card_dim i

lemma ev_eq (i : Fin (Fintype.card ι)) : ⟪T (hT.eigenvectorBasis card_dim i), hT.eigenvectorBasis card_dim i⟫ = ev hT i := by
  rw [ev_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, (hT.eigenvectorBasis card_dim).norm_eq_one]; norm_num

lemma ev_low (lo : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪T u, u⟫) (i : Fin (Fintype.card ι)) : c ≤ ev hT i := by
  have := lo (hT.eigenvectorBasis card_dim i)
  rw [ev_eq, (hT.eigenvectorBasis card_dim).norm_eq_one] at this
  linarith

lemma ev_high (hi : ∀ u, ⟪T u, u⟫ ≤ C * ‖u‖ ^ 2) (i : Fin (Fintype.card ι)) : ev hT i ≤ C := by
  have := hi (hT.eigenvectorBasis card_dim i)
  rw [ev_eq, (hT.eigenvectorBasis card_dim).norm_eq_one] at this
  linarith

lemma form_eq (v : Sp (Fin (Fintype.card ι))) : ⟪T ((hT.eigenvectorBasis card_dim).repr.symm v), (hT.eigenvectorBasis card_dim).repr.symm v⟫ = ∑ i, ev hT i * v i ^ 2 := by
  set b := hT.eigenvectorBasis card_dim
  have e : b.repr.symm v = ∑ i, v i • b i := by rw [← b.sum_repr_symm]
  have t : T (b.repr.symm v) = ∑ i, (ev hT i * v i) • b i := by
    rw [e, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, ev_apply, smul_smul, mul_comm]
  rw [t, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left]
  have : ⟪b i, b.repr.symm v⟫ = v i := by rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [this]; ring

/-- The Gaussian integral is a product over the eigenvalues. -/
theorem gs_prod : gs T = ∏ i, √(2 * Real.pi / ev hT i) := by
  set b := hT.eigenvectorBasis card_dim
  unfold gs
  rw [← (b.repr.symm.measurePreserving).integral_comp b.repr.symm.toHomeomorph.measurableEmbedding, ← (PiLp.volume_preserving_toLp (Fin (Fintype.card ι))).integral_comp (MeasurableEquiv.toLp 2 (Fin (Fintype.card ι) → ℝ)).measurableEmbedding]
  have e : ∀ v : Fin (Fintype.card ι) → ℝ, Real.exp (-(⟪T (b.repr.symm (WithLp.toLp 2 v)), b.repr.symm (WithLp.toLp 2 v)⟫ / 2)) = ∏ i, Real.exp (-(ev hT i / 2) * v i ^ 2) := fun v => by
    rw [form_eq, ← Real.exp_sum]
    congr 1
    rw [sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by show -(ev hT i * v i ^ 2 / 2) = _; ring
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => Real.exp (-(ev hT i / 2) * x ^ 2))]
  refine prod_congr rfl fun i _ => ?_
  rw [integral_gaussian]
  congr 1
  rw [div_div_eq_mul_div, mul_comm]

lemma gs_log (c0 : 0 < c) (lo : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪T u, u⟫) : 0 < gs T ∧ Real.log (gs T) = ∑ i, (Real.log (2 * Real.pi) - Real.log (ev hT i)) / 2 := by
  have p : ∀ i, 0 < ev hT i := fun i => c0.trans_le (ev_low hT lo i)
  have q : ∀ i, 0 < 2 * Real.pi / ev hT i := fun i => div_pos (by positivity) (p i)
  rw [gs_prod hT]
  refine ⟨prod_pos fun i _ => Real.sqrt_pos.2 (q i), ?_⟩
  rw [Real.log_prod fun i _ => (Real.sqrt_pos.2 (q i)).ne']
  exact sum_congr rfl fun i _ => by rw [Real.log_sqrt (q i).le, Real.log_div (by positivity) (p i).ne']

/-- The trace of a power of `1 - T / m`. -/
lemma tr_pow (m : ℝ) (k : ℕ) : LinearMap.trace ℝ (Sp ι) ((1 - m⁻¹ • T) ^ k) = ∑ i, (1 - m⁻¹ * ev hT i) ^ k := by
  set b := hT.eigenvectorBasis card_dim
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (1 - m⁻¹ • T) (b i) = (1 - m⁻¹ * ev hT i) • b i := by
    show b i - m⁻¹ • T (b i) = _
    rw [ev_apply, smul_smul, sub_smul, one_smul]
  have h : ((1 - m⁻¹ • T) ^ k) (b i) = (1 - m⁻¹ * ev hT i) ^ k • b i := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h1, smul_smul, pow_succ]
  rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; norm_num

/-- The sum of the traces that replaces the logarithm. -/
def poly (T : Sp ι →ₗ[ℝ] Sp ι) (m : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, LinearMap.trace ℝ (Sp ι) ((1 - m⁻¹ • T) ^ (k + 1)) / (k + 1)

include hT in
lemma log_close (c0 : 0 < c) (cC : c ≤ C) (lo : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪T u, u⟫) (hi : ∀ u, ⟪T u, u⟫ ≤ C * ‖u‖ ^ 2) (n : ℕ) :
    |2 * Real.log (gs T) - Fintype.card ι * (Real.log (2 * Real.pi) - Real.log C) - poly T C n| ≤ Fintype.card ι * ((1 - c / C) ^ (n + 1) / (c / C)) := by
  have C0 : 0 < C := c0.trans_le cC
  have s : 2 * Real.log (gs T) - Fintype.card ι * (Real.log (2 * Real.pi) - Real.log C) - poly T C n = -∑ i, ((∑ k ∈ range n, (1 - C⁻¹ * ev hT i) ^ (k + 1) / (k + 1)) + Real.log (1 - (1 - C⁻¹ * ev hT i))) := by
    unfold poly
    simp only [tr_pow hT]
    rw [(gs_log hT c0 lo).2, sum_add_distrib, sum_comm]
    simp only [sum_div]
    have l : ∀ i, Real.log (1 - (1 - C⁻¹ * ev hT i)) = Real.log (ev hT i) - Real.log C := fun i => by
      rw [sub_sub_cancel, Real.log_mul (inv_pos.2 C0).ne' (c0.trans_le (ev_low hT lo i)).ne', Real.log_inv]; ring
    simp only [l, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
    ring
  rw [s, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b : ∀ i ∈ (univ : Finset (Fin (Fintype.card ι))), |(∑ k ∈ range n, (1 - C⁻¹ * ev hT i) ^ (k + 1) / (k + 1)) + Real.log (1 - (1 - C⁻¹ * ev hT i))| ≤ (1 - c / C) ^ (n + 1) / (c / C) := fun i _ => by
    have a1 := ev_low hT lo i
    have a2 := ev_high hT hi i
    have a3 : 0 ≤ 1 - C⁻¹ * ev hT i := by
      have : C⁻¹ * ev hT i ≤ C⁻¹ * C := by gcongr
      rw [inv_mul_cancel₀ C0.ne'] at this; linarith
    have a4 : 1 - C⁻¹ * ev hT i ≤ 1 - c / C := by
      have : C⁻¹ * c ≤ C⁻¹ * ev hT i := by gcongr
      rw [div_eq_inv_mul]; linarith
    have cc : 0 < c / C := div_pos c0 C0
    refine (Real.abs_log_sub_add_sum_range_le (by rw [abs_of_nonneg a3]; linarith) n).trans ?_
    rw [abs_of_nonneg a3]
    exact div_le_div₀ (pow_nonneg (a3.trans a4) _) (pow_le_pow_left₀ a3 a4 _) cc (by linarith)
  refine (sum_le_sum b).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Two boxes, one Gaussian.** -/
theorem close {κ : Type} [Fintype κ] [DecidableEq κ] {T' : Sp κ →ₗ[ℝ] Sp κ} (hT' : T'.IsSymmetric) (hT : T.IsSymmetric) (c0 : 0 < c) (cC : c ≤ C)
    (lo : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪T u, u⟫) (hi : ∀ u, ⟪T u, u⟫ ≤ C * ‖u‖ ^ 2) (lo' : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪T' u, u⟫) (hi' : ∀ u, ⟪T' u, u⟫ ≤ C * ‖u‖ ^ 2)
    (two : Fintype.card κ = 2 * Fintype.card ι) {n : ℕ} (tr : ∀ k < n, LinearMap.trace ℝ (Sp κ) ((1 - C⁻¹ • T') ^ (k + 1)) = 2 * LinearMap.trace ℝ (Sp ι) ((1 - C⁻¹ • T) ^ (k + 1))) :
    |2 * Real.log (gs T) - Real.log (gs T')| ≤ 2 * Fintype.card ι * ((1 - c / C) ^ (n + 1) / (c / C)) := by
  have a := abs_le.1 (log_close hT c0 cC lo hi n)
  have b := abs_le.1 (log_close hT' c0 cC lo' hi' n)
  have p : poly T' C n = 2 * poly T C n := by
    unfold poly; rw [mul_sum]
    exact sum_congr rfl fun k hk => by rw [tr k (mem_range.1 hk), mul_div_assoc]
  have q : (Fintype.card κ : ℝ) = 2 * Fintype.card ι := by exact_mod_cast two
  rw [p, q] at b
  rw [abs_le]
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]

end YMGap.Gauss
end
#print axioms YMGap.Gauss.close

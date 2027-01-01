import YMGap.Exchange

/-! # Twice the time squares the cost of a twist

Let `c` be a symmetry of one step with `c (c x) = x`. The cost of closing the lattice with `c` is `D(t) = Z(t) - Z_c(t)`. Then `D(2t) ≤ D(t)² / 2` for even `t`. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.TwoTime YMGap.Exchange
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Square

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

/-- The cost of a twist for `n + 1` steps. -/
def defect (β : ℝ) (n : ℕ) (c : SConfigG G S → SConfigG G S) : ℝ :=
  ∫ x, kpowG G β n (x, x) ∂(sHaarG G (S := S)) - ∫ x, kpowG G β n (x, c x) ∂(sHaarG G (S := S))

variable (hβ : 0 ≤ β) {c : SConfigG G S → SConfigG G S} (hc : MeasurePreserving c (sHaarG G (S := S)) (sHaarG G (S := S)))
  (sym : ∀ x y, kernel β (c x) (c y) = kernel β x y) (two : ∀ x, c (c x) = x)

include hc in
lemma subst_int {g : SConfigG G S → ℝ} (hg : Measurable g) : ∫ x, g (c x) ∂(sHaarG G (S := S)) = ∫ x, g x ∂(sHaarG G (S := S)) := by
  have h := integral_map (μ := sHaarG G (S := S)) hc.measurable.aemeasurable (f := g) (by rw [hc.map_eq]; exact hg.aestronglyMeasurable)
  rw [hc.map_eq] at h; exact h.symm

include hc sym in
lemma pow_sym (n : ℕ) : ∀ x y : SConfigG G S, kpowG G β n (c x, c y) = kpowG G β n (x, y) := by
  induction n with
  | zero => exact sym
  | succ n ih =>
    intro x y
    have e : ∀ u v : SConfigG G S, kpowG G β (n + 1) (u, v) = ∫ z, kernel β u z * kpowG G β n (z, v) ∂(sHaarG G (S := S)) := fun _ _ => rfl
    rw [e, e, ← subst_int hc (g := fun z => kernel β (c x) z * kpowG G β n (z, c y)) ((row_meas β (c x)).mul (col_meas β n (c y)))]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; rw [sym, ih])

attribute [local irreducible] kpowG

/-- The odd part of the kernel. -/
def odd (β : ℝ) (c : SConfigG G S → SConfigG G S) (n : ℕ) (x y : SConfigG G S) : ℝ := (kpowG G β n (x, y) - kpowG G β n (c x, y)) / 2

lemma odd_meas (n : ℕ) (x : SConfigG G S) : Measurable fun y => odd β c n x y :=
  (((measurable_kpow β n).comp measurable_prodMk_left).sub ((measurable_kpow β n).comp measurable_prodMk_left)).div_const 2

include hβ in
lemma odd_le (n : ℕ) (x y : SConfigG G S) : |odd β c n x y| ≤ 1 := by
  unfold odd
  have a := abs_le.1 (abs_kpow_le (G := G) hβ n (x, y)); have b := abs_le.1 (abs_kpow_le (G := G) hβ n (c x, y))
  exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

include hβ hc sym two in
lemma odd_conv (n : ℕ) (x y : SConfigG G S) : ∫ z, odd β c n x z * odd β c n y z ∂(sHaarG G (S := S)) = odd β c (n + 1 + n) x y := by
  have i : ∀ u v : SConfigG G S, Integrable (fun z => kpowG G β n (u, z) * kpowG G β n (v, z)) (sHaarG G (S := S)) := fun u v =>
    bdd_int _ (((measurable_kpow β n).comp measurable_prodMk_left).mul ((measurable_kpow β n).comp measurable_prodMk_left)) (C := 1) fun z => by
      rw [abs_mul]; exact mul_le_one₀ (abs_kpow_le hβ n _) (abs_nonneg _) (abs_kpow_le hβ n _)
  have e : ∀ z, odd β c n x z * odd β c n y z = (1 / 4) * ((kpowG G β n (x, z) * kpowG G β n (y, z) - kpowG G β n (x, z) * kpowG G β n (c y, z)) -
      (kpowG G β n (c x, z) * kpowG G β n (y, z) - kpowG G β n (c x, z) * kpowG G β n (c y, z))) := fun z => by unfold odd; ring
  simp_rw [e]
  have i1 : Integrable (fun z => kpowG G β n (x, z) * kpowG G β n (y, z) - kpowG G β n (x, z) * kpowG G β n (c y, z)) (sHaarG G (S := S)) := (i x y).sub (i x (c y))
  have i2 : Integrable (fun z => kpowG G β n (c x, z) * kpowG G β n (y, z) - kpowG G β n (c x, z) * kpowG G β n (c y, z)) (sHaarG G (S := S)) := (i (c x) y).sub (i (c x) (c y))
  rw [integral_const_mul, integral_sub i1 i2, integral_sub (i x y) (i x (c y)), integral_sub (i (c x) y) (i (c x) (c y)), chain_rule hβ, chain_rule hβ, chain_rule hβ, chain_rule hβ,
    pow_sym hc sym, ← pow_sym hc sym (n + 1 + n) x (c y), two]
  unfold odd; ring

include hβ hc sym two in
lemma odd_cs (n : ℕ) (x y : SConfigG G S) : odd β c (n + 1 + n) x y ^ 2 ≤ odd β c (n + 1 + n) x x * odd β c (n + 1 + n) y y := by
  have g := gram (sHaarG G (S := S)) (odd_meas (β := β) (c := c) n x) (odd_meas (β := β) (c := c) n y) (odd_le hβ n x) (odd_le hβ n y)
  rw [odd_conv hβ hc sym two, odd_conv hβ hc sym two, odd_conv hβ hc sym two] at g
  have : 0 ≤ ∫ u, ∫ v, (odd β c n x u * odd β c n y v - odd β c n x v * odd β c n y u) ^ 2 ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) :=
    integral_nonneg fun u => integral_nonneg fun v => sq_nonneg _
  linarith

include hβ hc in
lemma defect_odd (n : ℕ) : defect β n c = 2 * ∫ x, odd β c n x x ∂(sHaarG G (S := S)) := by
  have i1 := bdd_int (sHaarG G (S := S)) ((measurable_kpow (G := G) (S := S) β n).comp (measurable_id.prodMk measurable_id)) fun x => abs_kpow_le hβ n _
  have i2 := bdd_int (sHaarG G (S := S)) ((measurable_kpow (G := G) (S := S) β n).comp (measurable_id.prodMk hc.measurable)) fun x => abs_kpow_le hβ n _
  have s := integral_sub i1 i2
  simp only [Function.comp_apply, id] at s
  unfold defect
  rw [← s, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold odd; simp only; rw [kpow_symm hβ n (c x) x]; ring

include hβ hc in
lemma odd_dia (n : ℕ) : Integrable (fun x => odd β c n x x) (sHaarG G (S := S)) :=
  bdd_int _ ((((measurable_kpow β n).comp (measurable_id.prodMk measurable_id)).sub ((measurable_kpow β n).comp (hc.measurable.prodMk measurable_id))).div_const 2) fun x => odd_le hβ n x x

include hβ hc sym two in
lemma defect_nonneg (n : ℕ) : 0 ≤ defect β (n + 1 + n) c := by
  rw [defect_odd hβ hc]
  refine mul_nonneg two_pos.le (integral_nonneg fun x => ?_)
  simp only [Pi.zero_apply]
  rw [← odd_conv hβ hc sym two]; exact integral_nonneg fun z => mul_self_nonneg _

include hβ hc sym two in
/-- **The cost is squared.** -/
theorem defect_sq (n : ℕ) : defect β (n + 1 + n + 1 + (n + 1 + n)) c ≤ defect β (n + 1 + n) c ^ 2 / 2 := by
  set N := n + 1 + n with hN
  have dia := odd_dia (G := G) (S := S) hβ hc N
  have h : ∫ x, odd β c (N + 1 + N) x x ∂(sHaarG G (S := S)) ≤ ∫ x, odd β c N x x * ∫ y, odd β c N y y ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := by
    refine integral_mono (odd_dia hβ hc _) (dia.mul_const _) fun x => ?_
    simp only
    rw [← odd_conv hβ hc sym two, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_self_nonneg _) (dia.const_mul _) (Eventually.of_forall fun z => ?_)
    simp only
    rw [← sq]; exact odd_cs hβ hc sym two n x z
  rw [integral_mul_const] at h
  rw [defect_odd hβ hc, defect_odd hβ hc]
  nlinarith

end YMGap.Square
end
#print axioms YMGap.Square.defect_sq

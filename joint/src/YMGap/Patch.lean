import YMGap.BoxDecay

/-! # One patch controls all sizes

The sum of the projections `1 - E b` over all blocks `b` generates the block dynamics of a measure. Knabe's argument for quantum spin chains (J. Stat. Phys. 52, 1988)
applies to it: a spectral gap of the sum over one patch of blocks, large enough compared with the inverse size of the patch, gives a gap of
the sum over all blocks, with a bound that does not depend on their number. -/

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxDecay
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Patch

section Vectors
variable {β σ H : Type*} [Fintype β] [DecidableEq β] [Fintype σ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The number of patches that contain two given blocks. -/
def both (A : σ → Finset β) (b v : β) : ℕ := (Finset.univ.filter fun s => b ∈ A s ∧ v ∈ A s).card

lemma self_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

lemma norm_sum_sq (s : Finset β) (x : β → H) : ‖∑ b ∈ s, x b‖ ^ 2 = ∑ b ∈ s, ∑ v ∈ s, (⟪x b, x v⟫_ℂ).re := by
  rw [← self_re, sum_inner, Complex.re_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [inner_sum, Complex.re_sum]

open Classical in
/-- **Knabe's inequality for vectors.** Vectors of distant blocks have nonnegative products; the patches have the bound `ε` on average. -/
theorem knabe (x : β → H) (R : β → β → Prop) (far : ∀ b v, b ≠ v → ¬ R b v → 0 ≤ (⟪x b, x v⟫_ℂ).re)
    (A : σ → Finset β) {a : ℕ} (ha : ∀ b, both A b b = a) {D ε : ℝ}
    (hD : ∀ b, ∑ v ∈ Finset.univ.filter (fun v => b ≠ v ∧ R b v), ((a : ℝ) - both A b v) ≤ D)
    (hR : ∀ b v, R b v → R v b)
    (hp : ε * ∑ s, ∑ b ∈ A s, ‖x b‖ ^ 2 ≤ ∑ s, ‖∑ b ∈ A s, x b‖ ^ 2) :
    (ε * a - D) * ∑ b, ‖x b‖ ^ 2 ≤ a * ‖∑ b, x b‖ ^ 2 := by
  have cle : ∀ b v, both A b v ≤ a := fun b v => by
    rw [← ha b]; exact Finset.card_le_card fun s hs => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact ⟨hs.1, hs.1⟩
  have csymm : ∀ b v, both A b v = both A v b := fun b v => by unfold both; congr 1; ext s; simp [and_comm]
  let r : β → β → ℝ := fun b v => (⟪x b, x v⟫_ℂ).re
  have rabs : ∀ b v, -r b v ≤ (‖x b‖ ^ 2 + ‖x v‖ ^ 2) / 2 := fun b v => by
    have h1 : |r b v| ≤ ‖x b‖ * ‖x v‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith [neg_abs_le (r b v), sq_nonneg (‖x b‖ - ‖x v‖)]
  have e1 : ∑ s, ‖∑ b ∈ A s, x b‖ ^ 2 = ∑ b, ∑ v, (both A b v : ℝ) * r b v := by
    have : ∀ s, ‖∑ b ∈ A s, x b‖ ^ 2 = ∑ b, ∑ v, if b ∈ A s ∧ v ∈ A s then r b v else 0 := fun s => by
      rw [norm_sum_sq, ← Finset.sum_subset (Finset.subset_univ (A s))]
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.sum_subset (Finset.subset_univ (A s))]
        · exact Finset.sum_congr rfl fun v hv => (if_pos ⟨hb, hv⟩).symm
        · exact fun v _ hv => if_neg fun h => hv h.2
      · exact fun b _ hb => Finset.sum_eq_zero fun v _ => if_neg fun h => hb h.1
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have e2 : ∑ s, ∑ b ∈ A s, ‖x b‖ ^ 2 = a * ∑ b, ‖x b‖ ^ 2 := by
    have : ∀ s, ∑ b ∈ A s, ‖x b‖ ^ 2 = ∑ b, if b ∈ A s ∧ b ∈ A s then ‖x b‖ ^ 2 else 0 := fun s => by
      simp [Finset.sum_ite_mem]
    simp_rw [this]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← ha b]; rfl
  let w : β → β → ℝ := fun b v => if b ≠ v ∧ R b v then (a : ℝ) - both A b v else 0
  have w0 : ∀ b v, 0 ≤ w b v := fun b v => by
    simp only [w]; split_ifs
    · exact sub_nonneg.2 (by exact_mod_cast cle b v)
    · exact le_rfl
  have wsymm : ∀ b v, w b v = w v b := fun b v => by
    simp only [w, csymm b v]
    congr 1
    exact propext ⟨fun h => ⟨h.1.symm, hR _ _ h.2⟩, fun h => ⟨h.1.symm, hR _ _ h.2⟩⟩
  have wD : ∀ b, ∑ v, w b v ≤ D := fun b => by
    simp only [w]; rw [← Finset.sum_filter]; exact hD b
  have pt : ∀ b v, (both A b v : ℝ) * r b v ≤ a * r b v + w b v * ((‖x b‖ ^ 2 + ‖x v‖ ^ 2) / 2) := fun b v => by
    have h1 : (both A b v : ℝ) ≤ a := by exact_mod_cast cle b v
    by_cases hbv : b = v
    · subst hbv; rw [ha b]; simp [w]
    · by_cases hr : R b v
      · have : w b v = (a : ℝ) - both A b v := if_pos ⟨hbv, hr⟩
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left (rabs b v) (sub_nonneg.2 h1)]
      · have : w b v = 0 := if_neg fun h => hr h.2
        rw [this, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_right h1 (far b v hbv hr)
  have e3 : ∑ b, ∑ v, w b v * ((‖x b‖ ^ 2 + ‖x v‖ ^ 2) / 2) = ∑ b, (∑ v, w b v) * ‖x b‖ ^ 2 := by
    have h1 : ∑ b, ∑ v, w b v * ‖x v‖ ^ 2 = ∑ b, (∑ v, w b v) * ‖x b‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by rw [wsymm]
    have h2 : ∑ b, ∑ v, w b v * ‖x b‖ ^ 2 = ∑ b, (∑ v, w b v) * ‖x b‖ ^ 2 :=
      Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    have h3 : ∀ b v, w b v * ((‖x b‖ ^ 2 + ‖x v‖ ^ 2) / 2) = (w b v * ‖x b‖ ^ 2) / 2 + (w b v * ‖x v‖ ^ 2) / 2 := fun b v => by ring
    simp_rw [h3, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [h1, h2]; ring
  have f1 : ε * (a * ∑ b, ‖x b‖ ^ 2) ≤ ∑ b, ∑ v, (both A b v : ℝ) * r b v := by
    rw [← e1, ← e2]; exact hp
  have f2 : ∑ b, ∑ v, (both A b v : ℝ) * r b v ≤ a * ‖∑ b, x b‖ ^ 2 + D * ∑ b, ‖x b‖ ^ 2 := by
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun v _ => pt b v).trans ?_
    simp_rw [Finset.sum_add_distrib]
    rw [e3, norm_sum_sq, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun b _ => (Finset.mul_sum _ _ _).ge) ?_
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (wD b) (sq_nonneg _)
  linarith

end Vectors

section Upgrade
variable {β V H : Type*} [Fintype β] [DecidableEq β] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (J N : V →ₗ[ℂ] H) (E : β → V →ₗ[ℂ] V)
  (hs : ∀ b f g, ⟪J (E b f), J g⟫_ℂ = ⟪J f, J (E b g)⟫_ℂ) (hi : ∀ b f, E b (E b f) = E b f)
  (hN : ∀ b f, N (f - E b f) = J (f - E b f)) (hN' : ∀ b f g, ⟪N f, J (g - E b g)⟫_ℂ = ⟪J f, J (g - E b g)⟫_ℂ)

include hs hi in
lemma inn (b : β) (f g : V) : ⟪J f, J (g - E b g)⟫_ℂ = ⟪J (f - E b f), J (g - E b g)⟫_ℂ := by
  have : ⟪J (E b f), J (g - E b g)⟫_ℂ = 0 := by
    rw [hs, map_sub, hi, sub_self, map_zero, inner_zero_right]
  rw [map_sub J f, inner_sub_left, this, sub_zero]

include hs hi hN hN' in
/-- **From a crude inequality to a uniform one.** If the sum of the projections is bounded below by `γ`, any constant in the variance inequality
can be replaced by `2 / γ`. -/
theorem upgrade {γ C : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (hC : 0 ≤ C)
    (hγ : ∀ f, γ * ∑ b, ‖J (f - E b f)‖ ^ 2 ≤ ‖∑ b, J (f - E b f)‖ ^ 2)
    (hc : ∀ f, ‖N f‖ ^ 2 ≤ C * ∑ b, ‖J (f - E b f)‖ ^ 2) (f : V) : ‖N f‖ ^ 2 ≤ 2 / γ * ∑ b, ‖J (f - E b f)‖ ^ 2 := by
  let q : V → ℝ := fun f => ∑ b, ‖J (f - E b f)‖ ^ 2
  have q0 : ∀ f, 0 ≤ q f := fun f => Finset.sum_nonneg fun b _ => sq_nonneg _
  rcases isEmpty_or_nonempty β with he | he
  · have := hc f
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at this ⊢; exact this
  let M : ℝ := Fintype.card β
  have M1 : 1 ≤ M := by simp only [M]; exact_mod_cast Fintype.card_pos
  have M0 : 0 < M := by linarith
  let ρ : ℝ := 1 - γ / M
  have hγM : γ / M ≤ 1 := by rw [div_le_one M0]; linarith
  have ρ0 : 0 ≤ ρ := sub_nonneg.2 hγM
  have ρ1 : ρ < 1 := by have : 0 < γ / M := by positivity
                        simp only [ρ]; linarith
  have step : ∀ C : ℝ, 0 ≤ C → (∀ f, ‖N f‖ ^ 2 ≤ C * q f) → ∀ f, ‖N f‖ ^ 2 ≤ (C * ρ + 2 / M) * q f := fun C hC hc f => by
    let g : V := ∑ b, (f - E b f)
    have Jg : J g = ∑ b, J (f - E b f) := map_sum _ _ _
    have Ng : N g = J g := by simp only [g]; rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun b _ => hN b f
    set h := ‖J g‖ ^ 2 with hh
    have a1 : (⟪N f, J g⟫_ℂ).re = q f := by
      rw [Jg, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hN', inn J E hs hi, self_re]
    have t2 : ∀ (t : ℝ) (x y : H), ‖x - (t : ℂ) • y‖ ^ 2 = ‖x‖ ^ 2 - 2 * t * (⟪x, y⟫_ℂ).re + t ^ 2 * ‖y‖ ^ 2 := fun t x y => by
      have := @norm_sub_sq ℂ H _ _ _ x ((t : ℂ) • y)
      rw [this, inner_smul_right, norm_smul, mul_pow]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.re_to_complex, Complex.re_ofReal_mul]
      ring
    have a2 : ‖N (f - ((1 / M : ℝ) : ℂ) • g)‖ ^ 2 = ‖N f‖ ^ 2 - 2 * (1 / M) * q f + (1 / M) ^ 2 * h := by
      rw [map_sub, map_smul, t2, Ng, a1]
    have a3 : q (f - ((1 / M : ℝ) : ℂ) • g) ≤ q f - 2 * (1 / M) * h + (1 / M) ^ 2 * (M * h) := by
      have b1 : ∀ b, ‖J (f - ((1 / M : ℝ) : ℂ) • g - E b (f - ((1 / M : ℝ) : ℂ) • g))‖ ^ 2 ≤
          ‖J (f - E b f)‖ ^ 2 - 2 * (1 / M) * (⟪J (f - E b f), J g⟫_ℂ).re + (1 / M) ^ 2 * h := fun b => by
        have e : f - ((1 / M : ℝ) : ℂ) • g - E b (f - ((1 / M : ℝ) : ℂ) • g) = (f - E b f) - ((1 / M : ℝ) : ℂ) • (g - E b g) := by
          rw [map_sub, map_smul, smul_sub]; abel
        rw [e, map_sub, map_smul, t2]
        have c1 : ⟪J (f - E b f), J (g - E b g)⟫_ℂ = ⟪J (f - E b f), J g⟫_ℂ := by
          have := congrArg (starRingEnd ℂ) (inn J E hs hi b g f)
          rw [inner_conj_symm, inner_conj_symm] at this
          exact this.symm
        have c2 := contr' J E hs hi b g
        rw [c1]
        have c3 := pow_le_pow_left₀ (norm_nonneg _) c2 2
        have c4 : (0 : ℝ) ≤ (1 / M) ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_left c3 c4]
      refine (Finset.sum_le_sum fun b _ => b1 b).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← sum_inner, ← Jg, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, self_re, ← hh]
      simp only [q, M]; ring
    have a4 := (hc (f - ((1 / M : ℝ) : ℂ) • g)).trans (mul_le_mul_of_nonneg_left a3 hC)
    rw [a2] at a4
    have a5 : γ * q f ≤ h := by rw [hh, Jg]; exact hγ f
    have h0' : 0 ≤ h := sq_nonneg _
    have e : q f - 2 * (1 / M) * h + (1 / M) ^ 2 * (M * h) = q f - h / M := by field_simp; ring
    rw [e] at a4
    have a6 : C * (γ * q f / M) ≤ C * (h / M) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a5 M0.le) hC
    have a7 : 0 ≤ (1 / M) ^ 2 * h := by positivity
    calc ‖N f‖ ^ 2 ≤ C * (q f - h / M) + 2 * (1 / M) * q f := by linarith
      _ ≤ C * q f - C * (γ * q f / M) + 2 * (1 / M) * q f := by linarith
      _ = _ := by simp only [ρ]; ring
  have all : ∀ k : ℕ, ∀ f, ‖N f‖ ^ 2 ≤ (2 / γ + C * ρ ^ k) * q f := fun k => by
    induction k with
    | zero => intro f; rw [pow_zero, mul_one]; exact (hc f).trans (mul_le_mul_of_nonneg_right (by have : 0 < 2 / γ := by positivity
                                                                                                  linarith) (q0 f))
    | succ k ih =>
      intro f
      refine (step _ (by positivity) ih f).trans_eq ?_
      congr 1
      simp only [ρ]; rw [pow_succ]; field_simp; ring
  have lim : Tendsto (fun k : ℕ => (2 / γ + C * ρ ^ k) * q f) atTop (𝓝 ((2 / γ + C * 0) * q f)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).const_mul C).const_add (2 / γ) |>.mul_const _
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim fun k => all k f

end Upgrade
end YMGap.Patch

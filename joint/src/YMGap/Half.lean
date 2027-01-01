import SylSpec

/-! # Half the time

Let `A(t)` be the box number in one direction, at fixed size in the other three. If the transfer matrix has a gap `m` then
`A(2n) ≤ 2 exp(-m n) (exp(A(n)) - 1)`. So a gap, and any bound on the number at half the time which is small against `m n`, give the box test.
The bound at half the time need not be small. The gap is stated without eigenvalues: `A(t) ≤ C exp(-m t)` for all `t`, where `C` may be as large as one likes,
and may depend on the mesh, the size and the coupling. -/

noncomputable section
open Set Filter Syl
open scoped Topology

namespace YMGap.Half

/-- The transfer matrix has gap at least `m`, seen from the partition function at large times. The constant is free. -/
def Gap (f : ℕ → ℝ) (m : ℝ) : Prop := ∃ C : ℝ, ∀ t : ℕ, 2 ≤ t → Af f t ≤ C * Real.exp (-(m * t))

/-- Ratios to the top eigenvalue. -/
lemma ratios {f : ℕ → ℝ} (h : Spec f) : ∃ (ι : Type) (r : ι → ℝ) (j : ι) (top : ℝ), 0 < top ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i ≤ 1) ∧ r j = 1 ∧
    ∀ t, 2 ≤ t → HasSum (fun i => r i ^ t) (f t / top ^ t) := by
  obtain ⟨ι, μ, j, h0, hm, hp, hs⟩ := h
  refine ⟨ι, fun i => μ i / μ j, j, μ j, hp, fun i => div_nonneg (h0 i) hp.le, fun i => (div_le_one hp).2 (hm i), div_self hp.ne', fun t ht => ?_⟩
  simpa only [div_pow] using (hs t ht).div_const (μ j ^ t)

section
variable {f : ℕ → ℝ} {ι : Type} {r : ι → ℝ} {j : ι} {top : ℝ}

lemma number_eq (h : Spec f) (ht : 0 < top) {t : ℕ} (h2 : 2 ≤ t) : Af f t = 2 * Real.log (f t / top ^ t) - Real.log (f (2 * t) / top ^ (2 * t)) := by
  have a := h.pos h2
  have b := h.pos (show 2 ≤ 2 * t by omega)
  rw [Af, Real.log_div a.ne' (by positivity), Real.log_div b.ne' (by positivity), Real.log_pow, Real.log_pow]
  push_cast; ring

/-- The partition function, in units of the ground state, is at most the exponential of the number. -/
lemma le_exp (h : Spec f) (ht : 0 < top) (r0 : ∀ i, 0 ≤ r i) (r1 : ∀ i, r i ≤ 1) (hs : ∀ t, 2 ≤ t → HasSum (fun i => r i ^ t) (f t / top ^ t))
    {t : ℕ} (h2 : 2 ≤ t) : f t / top ^ t ≤ Real.exp (Af f t) := by
  have a : 0 < f t / top ^ t := div_pos (h.pos h2) (by positivity)
  have b : 0 < f (2 * t) / top ^ (2 * t) := div_pos (h.pos (by omega)) (by positivity)
  have c : f (2 * t) / top ^ (2 * t) ≤ f t / top ^ t :=
    hasSum_le (fun i => pow_le_pow_of_le_one (r0 i) (r1 i) (by omega)) (hs _ (by omega)) (hs t h2)
  rw [← Real.log_le_iff_le_exp a, number_eq h ht h2]
  linarith [Real.log_le_log b c]

/-- The gap bounds every other eigenvalue. -/
lemma excited (h : Spec f) (ht : 0 < top) (r0 : ∀ i, 0 ≤ r i) (r1 : ∀ i, r i ≤ 1) (rj : r j = 1)
    (hs : ∀ t, 2 ≤ t → HasSum (fun i => r i ^ t) (f t / top ^ t)) {m : ℝ} (hg : Gap f m) {i : ι} (hi : i ≠ j) : r i ≤ Real.exp (-m) := by
  classical
  obtain ⟨C, hC⟩ := hg
  have key : ∀ t : ℕ, 2 ≤ t → (r i * Real.exp m) ^ t ≤ 2 * C := fun t h2 => by
    have h1 : 1 + r i ^ t ≤ f t / top ^ t := by
      have := sum_le_hasSum {j, i} (fun k _ => pow_nonneg (r0 k) t) (hs t h2)
      rwa [Finset.sum_pair hi.symm, rj, one_pow] at this
    have y0 : 0 ≤ r i ^ t := pow_nonneg (r0 i) t
    have y1 : r i ^ t ≤ 1 := pow_le_one₀ (r0 i) (r1 i)
    have h3 : Real.log (1 + r i ^ t) ≤ Af f t := (Real.log_le_iff_le_exp (by linarith)).2 (h1.trans (le_exp h ht r0 r1 hs h2))
    have h4 : r i ^ t / 2 ≤ Real.log (1 + r i ^ t) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
      rw [show 1 - (1 + r i ^ t)⁻¹ = r i ^ t / (1 + r i ^ t) by field_simp; ring]
      exact div_le_div_of_nonneg_left y0 (by linarith) (by linarith)
    have h5 : r i ^ t ≤ 2 * C * Real.exp (-(m * t)) := by linarith [hC t h2]
    rw [mul_pow, ← Real.exp_nat_mul, show (t : ℝ) * m = m * t by ring]
    calc r i ^ t * Real.exp (m * t) ≤ 2 * C * Real.exp (-(m * t)) * Real.exp (m * t) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = 2 * C := by rw [mul_assoc, ← Real.exp_add]; simp
  have : r i * Real.exp m ≤ 1 := by
    by_contra hh
    push Not at hh
    obtain ⟨t, h1, h2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hh).eventually_gt_atTop (2 * C)).and (eventually_ge_atTop 2) |>.exists
    exact absurd (key t h2) (not_le.2 h1)
  rw [Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos m)).2 this

/-- **From half the time to the full time.** -/
theorem half_time (h : Spec f) {m : ℝ} (hg : Gap f m) {n : ℕ} (hn : 2 ≤ n) :
    Af f (2 * n) ≤ 2 * Real.exp (-(m * n)) * (Real.exp (Af f n) - 1) := by
  classical
  obtain ⟨ι, r, j, top, ht, r0, r1, rj, hs⟩ := ratios h
  set q := Real.exp (-(m * n)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have h1 : f (2 * n) / top ^ (2 * n) ≤ q * (f n / top ^ n) + (1 - q) := by
    refine hasSum_le (fun i => ?_) (hs _ (by omega)) (((hs n hn).mul_left q).add (hasSum_ite_eq j (1 - q)))
    by_cases hi : i = j
    · simp [hi, rj]
    · have h2 : r i ^ n ≤ q := by
        refine (pow_le_pow_left₀ (r0 i) (excited h ht r0 r1 rj hs hg hi) n).trans_eq ?_
        rw [← Real.exp_nat_mul, hq]; congr 1; ring
      simp only [hi, if_false, add_zero]
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (r0 i) n)
  have h3 : 1 ≤ f (2 * (2 * n)) / top ^ (2 * (2 * n)) := by
    have := le_hasSum (hs (2 * (2 * n)) (by omega)) j (fun k _ => pow_nonneg (r0 k) _)
    rwa [rj, one_pow] at this
  have h4 : 0 < f (2 * n) / top ^ (2 * n) := div_pos (h.pos (by omega)) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left (le_exp h ht r0 r1 hs hn) hq0.le
  rw [number_eq h ht (show 2 ≤ 2 * n by omega)]
  nlinarith [Real.log_le_sub_one_of_pos h4, Real.log_nonneg h3]

/-- **Any bound will do**, if it is small against the gap times the time. -/
theorem passes (h : Spec f) {m : ℝ} (hg : Gap f m) {n : ℕ} (hn : 2 ≤ n) (hK : Af f n + 4 ≤ m * n) : Af f (2 * n) ≤ 0.058 := by
  refine (half_time h hg hn).trans ?_
  have h1 : Real.exp (-(m * n)) * Real.exp (Af f n) ≤ Real.exp (-4) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-4) ≤ 0.029 := by
    have h3 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
  nlinarith [Real.exp_pos (-(m * n))]

end

end YMGap.Half
end
#print axioms YMGap.Half.half_time
#print axioms YMGap.Half.passes

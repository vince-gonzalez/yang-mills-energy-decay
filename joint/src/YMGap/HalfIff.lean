import YMGap.HalfClay

/-! # The gap condition is equivalent to the box inequality

The number at half the time is at most 64 times the number of the smaller box. So the gap condition asks for no more than the box inequality does, and the
bound it needs can be read off from one ordinary box. -/

noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter Syl
open scoped Topology

namespace YMGap.Half

section
variable {f : ℕ → ℝ}

/-- Twice the time at most doubles the number. -/
lemma number_double (h : Spec f) {n : ℕ} (hn : 2 ≤ n) : Af f (2 * n) ≤ 2 * Af f n := by
  obtain ⟨ι, r, j, top, ht, r0, r1, rj, hs⟩ := ratios h
  have h1 : f (2 * n) / top ^ (2 * n) ≤ f n / top ^ n :=
    hasSum_le (fun i => pow_le_pow_of_le_one (r0 i) (r1 i) (by omega)) (hs _ (by omega)) (hs n hn)
  have h3 : 1 ≤ f (2 * (2 * n)) / top ^ (2 * (2 * n)) := by
    have := le_hasSum (hs (2 * (2 * n)) (by omega)) j (fun k _ => pow_nonneg (r0 k) _)
    rwa [rj, one_pow] at this
  have h4 : 0 < f (2 * n) / top ^ (2 * n) := div_pos (h.pos (by omega)) (by positivity)
  have h5 := (Real.log_le_iff_le_exp h4).2 (h1.trans (le_exp h ht r0 r1 hs hn))
  rw [number_eq h ht (show 2 ≤ 2 * n by omega)]
  linarith [Real.log_nonneg h3]

/-- A small number at one time gives a gap. -/
lemma gap_of_number (h : Spec f) {m : ℝ} {s : ℕ} (hs2 : 2 ≤ s) (hA : Real.exp (Af f s) - 1 ≤ Real.exp (-(m * s))) : Gap f m := by
  classical
  obtain ⟨ι, r, j, top, ht, r0, r1, rj, hs⟩ := ratios h
  have hr : ∀ i, i ≠ j → r i ≤ Real.exp (-m) := fun i hi => by
    have h1 : 1 + r i ^ s ≤ f s / top ^ s := by
      have := sum_le_hasSum {j, i} (fun k _ => pow_nonneg (r0 k) s) (hs s hs2)
      rwa [Finset.sum_pair hi.symm, rj, one_pow] at this
    have h2 : r i ^ s ≤ Real.exp (-m) ^ s := by
      rw [← Real.exp_nat_mul, show (s : ℝ) * -m = -(m * s) by ring]
      linarith [h1.trans (le_exp h ht r0 r1 hs hs2)]
    exact le_of_pow_le_pow_left₀ (by omega) (Real.exp_pos _).le h2
  refine ⟨2 * Real.exp (m * 2) * (f 2 / top ^ 2), fun t h2 => ?_⟩
  set q := Real.exp (-(m * t)) * Real.exp (m * 2) with hq
  have hq0 : 0 < q := by positivity
  have h1 : f t / top ^ t ≤ q * (f 2 / top ^ 2) + 1 := by
    refine hasSum_le (fun i => ?_) (hs t h2) (((hs 2 le_rfl).mul_left q).add (hasSum_ite_eq j 1))
    by_cases hi : i = j
    · simp [hi, rj, hq0.le]
    · simp only [hi, if_false, add_zero]
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h2
      have h3 : r i ^ u ≤ q := by
        refine (pow_le_pow_left₀ (r0 i) (hr i hi) u).trans_eq ?_
        rw [← Real.exp_nat_mul, hq, ← Real.exp_add]; congr 1; push_cast; ring
      rw [pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (r0 i) 2)
  have h3 : 1 ≤ f (2 * t) / top ^ (2 * t) := by
    have := le_hasSum (hs (2 * t) (by omega)) j (fun k _ => pow_nonneg (r0 k) _)
    rwa [rj, one_pow] at this
  have h4 : 0 < f t / top ^ t := div_pos (h.pos h2) (by positivity)
  rw [number_eq h ht h2, show 2 * Real.exp (m * 2) * (f 2 / top ^ 2) * Real.exp (-(m * t)) = 2 * (q * (f 2 / top ^ 2)) by rw [hq]; ring]
  linarith [Real.log_le_sub_one_of_pos h4, Real.log_nonneg h3]

end

section Widen
variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- Doubling one side of space multiplies the number by at most four, when that side is twice the time. -/
lemma widen (hZ : SymSpec Z) {n c d : ℕ} (hn : 2 ≤ n) (hc : 2 ≤ c) (hd : 2 ≤ d) : A4 Z n (2 * (2 * n)) c d ≤ 4 * A4 Z n (2 * n) c d := by
  have h1 : Af (fun t => Z t n c d) (2 * n) = 2 * Real.log (Z n (2 * n) c d) - Real.log (Z n (2 * (2 * n)) c d) := by
    simp only [Af]; rw [hZ.s01 (2 * n) n, hZ.s01 (2 * (2 * n)) n]
  have h2 : 0 ≤ Af (fun t => Z t n c d) (2 * n) := by
    have hs := hZ.spec n c d hn hc hd
    rw [hs.A_eq (by omega)]
    exact neg_nonneg.2 (Real.log_nonpos (hs.P_pos (by omega)).le (hs.P_le_one (by omega)))
  have h3 := number_double (hZ.spec (2 * n) c d (by omega) hc hd) hn
  have h4 : Af (fun t => Z t (2 * n) c d) (2 * n) = 2 * Real.log (Z (2 * n) (2 * n) c d) - Real.log (Z (2 * n) (2 * (2 * n)) c d) := by
    simp only [Af]; rw [hZ.s01 (2 * (2 * n)) (2 * n)]
  rw [h1] at h2; rw [h4] at h3
  simp only [A4, Af] at h3 ⊢
  linarith

/-- **Sixty-four.** -/
theorem sixty_four (hZ : SymSpec Z) {n : ℕ} (hn : 2 ≤ n) :
    A4 Z n (2 * (2 * n)) (2 * (2 * n)) (2 * (2 * n)) ≤ 64 * A4 Z n (2 * n) (2 * n) (2 * n) := by
  have a := widen hZ (c := 2 * (2 * n)) (d := 2 * (2 * n)) hn (by omega) (by omega)
  have b := widen hZ (c := 2 * (2 * n)) (d := 2 * n) hn (by omega) (by omega)
  have c := widen hZ (c := 2 * n) (d := 2 * n) hn (by omega) (by omega)
  have e1 := A4_rot3 hZ n (2 * n) (2 * (2 * n)) (2 * (2 * n))
  have e2 := A4_rot3 hZ n (2 * (2 * n)) (2 * (2 * n)) (2 * n)
  have e3 := A4_swap12 hZ n (2 * n) (2 * (2 * n)) (2 * n)
  have e4 := A4_rot3 hZ n (2 * (2 * n)) (2 * n) (2 * (2 * n))
  linarith

end Widen

variable {g : GaugeGroup}

/-- The number at half the time is at most 64 times the number of the box of side `n`. -/
lemma half_le (g : GaugeGroup) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) : Af (column g β n) n ≤ 64 * Level.number g β n := by
  have h := sixty_four (SylWilson.symSpec (PublicBridge.toUGroup g) hβ) hn
  rw [show 2 * (2 * n) = 4 * n by ring] at h
  exact h

/-- **The gap condition and the box inequality are the same statement.** -/
theorem gap_iff_box {B : Maxwell.Reference g} {run : Construction g} (hR : run.Realizes B) : GapCondition run ↔ Clay.BoxInequality run := by
  refine ⟨box_of_gap hR, ?_⟩
  rintro ⟨ell, hl, h⟩
  refine ⟨3200 * ell + 2, 1 / (200 * ell), by positivity, h.mono fun p hp => hp.mono fun N ⟨L, a, b, c⟩ => ?_⟩
  have hβ := SeedPublic.beta_pos hR.1 N p
  set e := run.family.mesh N with he
  have hm : 0 < e := by rw [he]; unfold WilsonFamily.mesh; exact inv_pos.2 (by exact_mod_cast (run.family.denominator N).pos)
  have hm1 : e ≤ 1 := by rw [he]; unfold WilsonFamily.mesh; exact inv_le_one_of_one_le₀ (by exact_mod_cast (run.family.denominator N).pos)
  have hL : (256 : ℝ) ≤ L := by exact_mod_cast a
  set n := ⌈1600 * ell / e⌉₊ with hn
  have n1 : 1600 * ell ≤ e * n := by
    have := Nat.le_ceil (1600 * ell / e); rw [div_le_iff₀ hm] at this; linarith
  have n2 : e * n ≤ 1600 * ell + e := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 1600 * ell / e by positivity)).le
    calc e * n ≤ e * (1600 * ell / e + 1) := mul_le_mul_of_nonneg_left this hm.le
      _ = _ := by field_simp
  have n3 : 1600 * (L : ℝ) ≤ n := le_of_mul_le_mul_left (by nlinarith) hm
  have n4 : L ≤ n := by exact_mod_cast (show (L : ℝ) ≤ n by linarith)
  have small : ∀ S : ℕ, n ≤ S → Level.number g (run.family.beta N p) S ≤ 2 * Real.exp (-((S : ℝ) / (100 * L))) := fun S hS =>
    Level.larger hβ a c (n4.trans hS)
  have hx : (16 : ℝ) ≤ n / (100 * L) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e16 : Real.exp (-((n : ℝ) / (100 * L))) ≤ 1 / 17 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp ((n : ℝ) / (100 * L))])
  have sq : Real.exp (-(((2 * n : ℕ) : ℝ) / (100 * L))) = Real.exp (-((n : ℝ) / (100 * L))) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨n, by omega, by push_cast; linarith, gap_of_number (column_spec g hβ.le (by omega)) (s := 2 * n) (by omega) ?_, ?_⟩
  · rw [← number_column]
    have h1 := small (2 * n) (by omega)
    rw [sq] at h1
    set x := Real.exp (-((n : ℝ) / (100 * L)))
    have x0 : 0 < x := Real.exp_pos _
    have h2 : x ≤ Real.exp (-(1 / (200 * ell) * e * (2 * n : ℕ))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      push_cast
      rw [show 1 / (200 * ell) * e * (2 * n) = e * n / (100 * ell) by field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 100 * n by positivity)]
    have h3 : Real.exp (2 * x ^ 2) ≤ 1 / (1 - 2 * x ^ 2) := by
      have := Real.add_one_le_exp (-(2 * x ^ 2))
      rw [Real.exp_neg] at this
      rw [one_div]
      exact (le_inv_comm₀ (Real.exp_pos _) (by nlinarith)).2 (by linarith)
    have h4 : 1 / (1 - 2 * x ^ 2) ≤ 1 + x := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith [mul_pos x0 x0, mul_pos (mul_pos x0 x0) x0]
    linarith [Real.exp_le_exp.2 h1]
  · have h1 := half_le g hβ.le (n := n) (by omega)
    have h2 := small n le_rfl
    have h3 : 8 ≤ 1 / (200 * ell) * e * n := by
      rw [show 1 / (200 * ell) * e * n = e * n / (200 * ell) by ring, le_div_iff₀ (by positivity)]; linarith
    have h5 : Level.number g (run.family.beta N p) n ≤ 0.058 := by
      have e2 : Real.exp (-((n : ℝ) / (100 * L))) ≤ 0.029 := by
        refine (Real.exp_le_exp.2 (neg_le_neg (show (4 : ℝ) ≤ _ by linarith))).trans ?_
        have h3 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
        rw [Real.exp_neg]
        exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
      linarith
    linarith

end YMGap.Half
end
#print axioms YMGap.Half.sixty_four
#print axioms YMGap.Half.gap_iff_box

import YMGap.Ground
import YMGap.Center

/-! # A box that passes the test does not feel a twist

Let a symmetry act on the slices, for example the multiplication of all links through a plane by an element of the center. Close the lattice in time with this symmetry. If the number of the
box test is `A`, the partition function changes by a factor of at least `2 exp (-A) - 1`. So a box can pass the test only if a center twist is almost free. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.TwoTime YMGap.Exchange YMGap.Ground YMGap.Center
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Twist

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

/-- **The Twist Bound.** Let `c` be a symmetry of one step. Close `2 (n + 1)` steps with `c`. The result is at least `2 exp (-A) - 1` times the partition function. -/
theorem twist_bound (hβ : 0 ≤ β) {c : SConfigG G S → SConfigG G S} (hc : MeasurePreserving c (sHaarG G (S := S)) (sHaarG G (S := S)))
    (sym : ∀ x y, kernel β (c x) (c y) = kernel β x y) (n : ℕ) :
    (2 * Real.exp (-number G S β n) - 1) * partitionG G (Site := RTorus (2 * (n + 1)) S) β ≤ ∫ x, kpowG G β (n + 1 + n) (x, c x) ∂(sHaarG G (S := S)) := by
  obtain ⟨f, mf, ⟨C, hC⟩, fpos, feig, f1⟩ := ground (G := G) (S := S) hβ
  have comp : ∀ {g : SConfigG G S → ℝ}, Measurable g → ∫ x, g (c x) ∂(sHaarG G (S := S)) = ∫ x, g x ∂(sHaarG G (S := S)) := fun {g} hg => by
    have h := integral_map (μ := sHaarG G (S := S)) hc.measurable.aemeasurable (f := g) (by rw [hc.map_eq]; exact hg.aestronglyMeasurable)
    rw [hc.map_eq] at h; exact h.symm
  have inv : ∀ᵐ x ∂(sHaarG G (S := S)), f (c x) = f x := by
    obtain ⟨g, gpos, hg⟩ := unique (G := G) (S := S) hβ
    obtain ⟨a, ha⟩ := hg f mf C hC feig
    obtain ⟨b, hb⟩ := hg (fun x => f (c x)) (mf.comp hc.measurable) C (fun y => hC _) fun x => by
      have h := comp (g := fun y => kernel β (c x) y * f y) ((row_meas β (c x)).mul mf)
      simp_rw [sym] at h
      rw [h, feig]
    have cpos : ∀ᵐ x ∂(sHaarG G (S := S)), 0 < f (c x) := hc.quasiMeasurePreserving.ae fpos
    have f2 : ∫ x, f (c x) * f (c x) ∂(sHaarG G (S := S)) = 1 := by rw [comp (g := fun y => f y * f y) (mf.mul mf), f1]
    have i1 : ∫ x, f x * f x ∂(sHaarG G (S := S)) = a ^ 2 * ∫ x, g x * g x ∂(sHaarG G (S := S)) := by
      rw [← integral_const_mul]; exact integral_congr_ae (by filter_upwards [ha] with x h; rw [h]; ring)
    have i2 : ∫ x, f (c x) * f (c x) ∂(sHaarG G (S := S)) = b ^ 2 * ∫ x, g x * g x ∂(sHaarG G (S := S)) := by
      rw [← integral_const_mul]; exact integral_congr_ae (by filter_upwards [hb] with x h; rw [h]; ring)
    rw [f1] at i1; rw [f2] at i2
    obtain ⟨x, h1, h2, h3, h4, h5⟩ := (ha.and (hb.and (gpos.and (fpos.and cpos)))).exists
    have a0 : 0 < a := by rw [h1] at h4; exact pos_of_mul_pos_left h4 h3.le
    have b0 : 0 < b := by rw [h2] at h5; exact pos_of_mul_pos_left h5 h3.le
    have g0 : (∫ x, g x * g x ∂(sHaarG G (S := S))) ≠ 0 := fun h => by rw [h, mul_zero] at i1; exact one_ne_zero i1
    have sq : a ^ 2 = b ^ 2 := mul_right_cancel₀ g0 (i1.symm.trans i2)
    have ab : a = b := (pow_left_inj₀ a0.le b0.le two_ne_zero).1 sq
    filter_upwards [ha, hb] with x h1 h2
    rw [h1, h2, ab]
  set l := top G S hβ ^ (n + 1) with hl
  have row : ∀ x : SConfigG G S, Measurable fun y => kpowG G β n (x, y) := fun x => (measurable_kpow β n).comp measurable_prodMk_left
  have b1 : ∀ (x y : SConfigG G S), |kpowG G β n (x, y)| ≤ 1 := fun x y => abs_kpow_le hβ n _
  have pt : ∀ x, f (c x) = f x → 4 * l ^ 2 * (f x * f x) ≤ kpowG G β (n + 1 + n) (x, x) + kpowG G β (n + 1 + n) (c x, c x) + 2 * kpowG G β (n + 1 + n) (x, c x) := fun x hx => by
    have kk : ∀ u v : SConfigG G S, Integrable (fun y => kpowG G β n (u, y) * kpowG G β n (v, y)) (sHaarG G (S := S)) := fun u v => mul_int hβ n u (row v) (b1 v)
    have kf : ∀ u : SConfigG G S, Integrable (fun y => kpowG G β n (u, y) * f y) (sHaarG G (S := S)) := fun u => mul_int hβ n u mf hC
    have ff : Integrable (fun y => f y * f y) (sHaarG G (S := S)) := bdd_int _ (mf.mul mf) (C := C * C) fun y => by
      rw [abs_mul]; exact mul_le_mul (hC y) (hC y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))
    have sq : 0 ≤ ∫ y, (kpowG G β n (x, y) + kpowG G β n (c x, y) - 2 * l * f x * f y) ^ 2 ∂(sHaarG G (S := S)) := integral_nonneg fun y => sq_nonneg _
    have e : ∀ y, (kpowG G β n (x, y) + kpowG G β n (c x, y) - 2 * l * f x * f y) ^ 2 =
        ((kpowG G β n (x, y) * kpowG G β n (x, y) + kpowG G β n (c x, y) * kpowG G β n (c x, y)) + (2 * (kpowG G β n (x, y) * kpowG G β n (c x, y)) + (2 * l * f x) ^ 2 * (f y * f y))) -
          (4 * l * f x) * (kpowG G β n (x, y) * f y + kpowG G β n (c x, y) * f y) := fun y => by ring
    simp_rw [e] at sq
    have t1 : Integrable (fun y => kpowG G β n (x, y) * kpowG G β n (x, y) + kpowG G β n (c x, y) * kpowG G β n (c x, y)) (sHaarG G (S := S)) := (kk x x).add (kk (c x) (c x))
    have t2 : Integrable (fun y => 2 * (kpowG G β n (x, y) * kpowG G β n (c x, y)) + (2 * l * f x) ^ 2 * (f y * f y)) (sHaarG G (S := S)) := ((kk x (c x)).const_mul 2).add (ff.const_mul _)
    have t3 : Integrable (fun y => kpowG G β n (x, y) * f y + kpowG G β n (c x, y) * f y) (sHaarG G (S := S)) := (kf x).add (kf (c x))
    rw [three _ t1 t2 (t3.const_mul (4 * l * f x)), integral_const_mul (4 * l * f x),
      integral_add (kk x x) (kk (c x) (c x)), integral_add ((kk x (c x)).const_mul 2) (ff.const_mul _), integral_add (kf x) (kf (c x)), integral_const_mul, integral_const_mul,
      chain_rule hβ, chain_rule hβ, chain_rule hβ, many hβ mf hC feig, many hβ mf hC feig, f1, hx, ← hl] at sq
    nlinarith
  have mk := measurable_kpow (G := G) (S := S) β (n + 1 + n)
  have b2 : ∀ p : SConfigG G S × SConfigG G S, |kpowG G β (n + 1 + n) p| ≤ 1 := abs_kpow_le hβ _
  have dia : Measurable fun x : SConfigG G S => kpowG G β (n + 1 + n) (x, x) := mk.comp (measurable_id.prodMk measurable_id)
  have dic : Measurable fun x : SConfigG G S => kpowG G β (n + 1 + n) (x, c x) := mk.comp (measurable_id.prodMk hc.measurable)
  have j1 := bdd_int (sHaarG G (S := S)) dia fun x => b2 _
  have j2 := bdd_int (sHaarG G (S := S)) (dia.comp hc.measurable) fun x => b2 _
  have j3 := bdd_int (sHaarG G (S := S)) dic fun x => b2 _
  have ff : Integrable (fun y => f y * f y) (sHaarG G (S := S)) := bdd_int _ (mf.mul mf) (C := C * C) fun y => by
    rw [abs_mul]; exact mul_le_mul (hC y) (hC y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))
  have main : 4 * l ^ 2 * 1 ≤ ∫ x, kpowG G β (n + 1 + n) (x, x) ∂(sHaarG G (S := S)) + ∫ x, kpowG G β (n + 1 + n) (x, x) ∂(sHaarG G (S := S)) +
      2 * ∫ x, kpowG G β (n + 1 + n) (x, c x) ∂(sHaarG G (S := S)) := by
    have t12 : Integrable (fun x => kpowG G β (n + 1 + n) (x, x) + kpowG G β (n + 1 + n) (c x, c x)) (sHaarG G (S := S)) := j1.add j2
    have t3 := j3.const_mul 2
    have e : ∫ x, (kpowG G β (n + 1 + n) (x, x) + kpowG G β (n + 1 + n) (c x, c x) + 2 * kpowG G β (n + 1 + n) (x, c x)) ∂(sHaarG G (S := S)) =
        ∫ x, kpowG G β (n + 1 + n) (x, x) ∂(sHaarG G (S := S)) + ∫ x, kpowG G β (n + 1 + n) (x, x) ∂(sHaarG G (S := S)) + 2 * ∫ x, kpowG G β (n + 1 + n) (x, c x) ∂(sHaarG G (S := S)) := by
      have a1 := integral_add t12 t3
      have a2 := integral_add j1 j2
      have a3 := comp dia
      simp only [Function.comp_apply] at a2
      rw [a1, a2, a3, integral_const_mul]
    rw [← e, ← f1, ← integral_const_mul]
    exact integral_mono_ae (ff.const_mul _) (t12.add t3) (inv.mono fun x hx => pt x hx)
  have part : ∀ (m N : ℕ) [NeZero N], N = m + 1 → partitionG G (Site := RTorus N S) β = ∫ a, kpowG G β m (a, a) ∂(sHaarG G (S := S)) := by
    rintro m _ _ rfl; exact partition_eq_trace hβ
  rw [← part (n + 1 + n) (2 * (n + 1)) (by ring)] at main
  have h2 : 0 < partitionG G (Site := RTorus (2 * (n + 1)) S) β := partition_pos hβ
  have q : partitionG G (Site := RTorus (4 * (n + 1)) S) β ≤ l ^ 2 * partitionG G (Site := RTorus (2 * (n + 1)) S) β := by
    obtain ⟨ι, μ, j0, m0, mle, mtop, -, hs⟩ := partition_eq_eigen_sum (G := G) (S := S) hβ
    have tr : ∀ (m N : ℕ) [NeZero N], N = m + 2 → HasSum (fun i => μ i ^ N) (partitionG G (Site := RTorus N S) β) := by rintro m _ _ rfl; exact hs m
    have s2 := tr (2 * n) (2 * (n + 1)) (by ring)
    have s4 := tr (4 * n + 2) (4 * (n + 1)) (by ring)
    refine hasSum_le (fun i => ?_) s4 (s2.mul_left (l ^ 2))
    have : l ^ 2 = μ j0 ^ (2 * (n + 1)) := by rw [hl, ← pow_mul, mtop, mul_comm]; rfl
    rw [this, show 4 * (n + 1) = 2 * (n + 1) + 2 * (n + 1) by ring, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (m0 i) (mle i) _) (pow_nonneg (m0 i) _)
  rw [exp_number hβ]
  have e : (2 * (partitionG G (Site := RTorus (4 * (n + 1)) S) β / partitionG G (Site := RTorus (2 * (n + 1)) S) β ^ 2) - 1) * partitionG G (Site := RTorus (2 * (n + 1)) S) β =
      2 * (partitionG G (Site := RTorus (4 * (n + 1)) S) β / partitionG G (Site := RTorus (2 * (n + 1)) S) β) - partitionG G (Site := RTorus (2 * (n + 1)) S) β := by field_simp
  have q' := (div_le_iff₀ h2).2 q
  rw [e]; linarith

variable {z : G.carrier} (hz : ∀ g, z * g = g * z) (i : Fin 3)

include hz in
/-- **A box that passes the test feels no center twist.** The level `0.058` leaves at least `0.884` of the partition function after any center twist. -/
theorem center_free (hβ : 0 ≤ β) (n : ℕ) (h : number G S β n ≤ 0.058) :
    0.884 * partitionG G (Site := RTorus (2 * (n + 1)) S) β ≤ ∫ x, kpowG G β (n + 1 + n) (x, center i z x) ∂(sHaarG G (S := S)) := by
  refine (mul_le_mul_of_nonneg_right ?_ (partition_pos hβ).le).trans (twist_bound hβ (center_pres i z) (center_kernel hz i) n)
  have := Real.add_one_le_exp (-number G S β n)
  norm_num at h ⊢
  linarith


end YMGap.Twist
end
#print axioms YMGap.Twist.twist_bound
#print axioms YMGap.Twist.center_free
#print axioms YMGap.Center.minusOne_ne

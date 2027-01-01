import YMGap.Sizes

/-! # The size that the erosion argument needs

With a rate that is eventually at most `ρ`, a width `m` and a length `T` can be chosen at mesh `a` so that the erosion argument works at every period, and the box has the size `a^(-θ)` up to a constant, with `θ` as close to `2 b ρ` as wanted. -/

set_option autoImplicit false
noncomputable section
open YangMills YangMills.Wilson
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Erosion

/-- An exponential of an exponential beats every exponential. -/
lemma small (C η : ℝ) {ε : ℝ} (e0 : 0 < ε) : ∀ᶠ S : ℝ in atTop, C * Real.exp (η * S) * Real.exp (-(Real.exp (ε * S) / 50)) ≤ 0.058 := by
  have u : Tendsto (fun S : ℝ => Real.exp (ε * S)) atTop atTop := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop e0)
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (η / ε) (1 / 50) (by norm_num)).comp u).const_mul C
  rw [mul_zero] at h
  refine (h.eventually_lt_const (show (0 : ℝ) < 0.058 by norm_num)).mono fun S hS => ?_
  refine le_trans (le_of_eq ?_) hS.le
  simp only [Function.comp_apply]
  rw [← Real.exp_mul, mul_assoc]
  congr 2
  · congr 1; field_simp
  · congr 1; ring

variable {g : GaugeGroup} {B : Maxwell.Reference g}

lemma size {run : Construction g} (hR : run.Realizes B) {b₀ x₁ ρ K κ q : ℝ} {R r : ℝ → ℝ} (L₀ : ℕ) (hL₀ : 256 ≤ L₀) (dR : ∀ x, x₁ ≤ x → HasDerivAt R (r x) x)
    (hr : ∀ x, x₁ ≤ x → r x ≤ ρ) (hρ : 1 ≤ ρ * (2 * wilsonOneLoop B)) (K0 : 0 ≤ K) (q0 : 0 ≤ q) (hq : q * (ρ * (2 * wilsonOneLoop B) - 1) < κ) :
    ∀ᶠ N in atTop, ∃ m k : ℕ, 1 ≤ m ∧ 1 ≤ k ∧ 1 ≤ run.family.mesh N * (1000 * (m * (L₀ * k)) : ℕ) ∧
      (∀ p, 8 * Real.exp (R (run.family.beta N p) - R b₀) ≤ m ∧ (16 + 9216 * run.family.beta N p) * (m : ℝ) ^ 3 * Real.exp (-((k : ℝ) / 50)) ≤ 0.058) ∧
      K * run.family.mesh N ^ κ * (run.family.mesh N * (1000 * (m * (L₀ * k)) : ℕ)) ^ q ≤ 0.05 := by
  obtain ⟨b, h⟩ := SpeedLock.law hR
  have ρ0 : 0 < ρ := by by_contra hh; nlinarith
  set e := κ - q * (ρ * (2 * wilsonOneLoop B) - 1) with he
  have e0 : 0 < e := by linarith
  set ε := e / (2 * (q * (ρ + 1) + 1)) with hε
  have p0 : 0 < q * (ρ + 1) + 1 := by positivity
  have ε0 : 0 < ε := by positivity
  have e1 : q * ((ρ + 1) * ε) ≤ e / 2 := by
    have : ε * (2 * (q * (ρ + 1) + 1)) = e := div_mul_cancel₀ _ (by positivity)
    nlinarith
  set w := 2 * wilsonOneLoop B + ε with hw
  have w0 : 0 < w := by positivity
  set θ := ρ * w with hθ
  have θ1 : 1 ≤ θ := by rw [hθ, hw, mul_add]; nlinarith [mul_pos ρ0 ε0]
  have e2 : q * (θ + ε - 1) ≤ κ - e / 2 := by rw [hθ, hw, he]; nlinarith only [e1, he]
  set D := R x₁ - ρ * x₁ - R b₀ with hD
  set C := 8 * Real.exp D + 1 with hC
  have C1 : 1 ≤ C := by rw [hC]; linarith [Real.exp_pos D]
  have l0 : (256 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
  set M := 2 * (L₀ : ℝ) * (C + 1) with hM
  have M0 : 0 < M := by positivity
  have ev := (SpeedLock.scale_top run).eventually (Handoff.tail (K * (1000 * (M + 1)) ^ q) (half_pos e0))
  have ev2 := (SpeedLock.scale_top run).eventually (small ((16 + 9216 * w) * (C + 1) ^ 3) (1 + 3 * θ) ε0)
  filter_upwards [h ε ε0, SpeedLock.beta_large hR x₁, SpeedLock.beta_large hR 0, (SpeedLock.scale_top run).eventually_ge_atTop 0, ev, ev2] with N h hx hp0 s0 hv hv2
  set S := SpeedLock.scale run N with hS
  have t1 : 1 ≤ Real.exp (θ * S) := Real.one_le_exp (mul_nonneg (by linarith) s0)
  have t2 : 1 ≤ Real.exp (ε * S) := Real.one_le_exp (mul_nonneg ε0.le s0)
  set m := ⌈C * Real.exp (θ * S)⌉₊ with hm
  set k := ⌈Real.exp (ε * S)⌉₊ with hk
  have mup : C * Real.exp (θ * S) ≤ m := Nat.le_ceil _
  have kup : Real.exp (ε * S) ≤ k := Nat.le_ceil _
  have mdn : (m : ℝ) ≤ (C + 1) * Real.exp (θ * S) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C * Real.exp (θ * S))).le
    linarith only [this, t1]
  have kdn : (k : ℝ) ≤ 2 * Real.exp (ε * S) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp (ε * S))).le
    linarith only [this, t2]
  have m1 : Real.exp (θ * S) ≤ m := by nlinarith only [mup, C1, t1]
  have k1 : (1 : ℝ) ≤ k := t2.trans kup
  have ae : run.family.mesh N = Real.exp (-S) := SpeedLock.mesh_eq run N
  refine ⟨m, k, by exact_mod_cast t1.trans m1, by exact_mod_cast k1, ?_, fun p => ⟨?_, ?_⟩, ?_⟩
  · have g1 : Real.exp S ≤ Real.exp (θ * S) := Real.exp_le_exp.2 (by nlinarith)
    have g3 : Real.exp (-S) * Real.exp S = 1 := by rw [← Real.exp_add]; simp
    have g4 : (1 : ℝ) ≤ 1000 * (L₀ * k) := by nlinarith
    have g5 : Real.exp S * 1 ≤ m * (1000 * (L₀ * k)) := mul_le_mul (g1.trans m1) g4 zero_le_one (Nat.cast_nonneg _)
    have g6 := mul_le_mul_of_nonneg_left g5 (Real.exp_pos (-S)).le
    rw [ae]; push_cast
    linarith only [g3, g6]
  · have g1 : ρ * x₁ - R x₁ ≤ ρ * run.family.beta N p - R (run.family.beta N p) :=
      Scale.grows (b₀ := x₁) (R := fun x => ρ * x - R x) (r := fun x => ρ - r x)
        (fun x hx _ => (((hasDerivAt_id' x).const_mul ρ).fun_sub (dR x hx)).congr_deriv (by ring)) (fun x hx _ => sub_nonneg.2 (hr x hx)) le_rfl (hx p)
    have g2 : ρ * run.family.beta N p ≤ θ * S := by
      rw [hθ, mul_assoc]; exact mul_le_mul_of_nonneg_left (h p).2 ρ0.le
    have g3 : Real.exp (R (run.family.beta N p) - R b₀) ≤ Real.exp D * Real.exp (θ * S) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by rw [hD]; linarith)
    refine le_trans ?_ mup
    rw [hC]; linarith only [g3, t1]
  · refine le_trans ?_ hv2
    have a1 : 16 + 9216 * run.family.beta N p ≤ (16 + 9216 * w) * Real.exp S := by
      have b1 : run.family.beta N p ≤ w * S := (h p).2
      have b2 := Real.add_one_le_exp S
      have b3 := mul_le_mul_of_nonneg_left b2 (by linarith only [w0] : 0 ≤ 16 + 9216 * w)
      nlinarith only [b1, b3, s0, w0]
    have a2 : (m : ℝ) ^ 3 ≤ (C + 1) ^ 3 * Real.exp (3 * θ * S) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) mdn 3
      rw [mul_pow, ← Real.exp_nat_mul] at this
      refine this.trans_eq ?_
      congr 2; push_cast; ring
    have a3 : Real.exp (-((k : ℝ) / 50)) ≤ Real.exp (-(Real.exp (ε * S) / 50)) := Real.exp_le_exp.2 (by linarith only [kup])
    have n1 : 0 ≤ (16 + 9216 * w) * Real.exp S := by positivity
    have n2 : 0 ≤ (C + 1) ^ 3 * Real.exp (3 * θ * S) := by positivity
    refine (mul_le_mul (mul_le_mul a1 a2 (by positivity) n1) a3 (Real.exp_pos _).le (mul_nonneg n1 n2)).trans_eq ?_
    have ex : Real.exp ((1 + 3 * θ) * S) = Real.exp S * Real.exp (3 * θ * S) := by rw [← Real.exp_add]; congr 1; ring
    rw [ex]; ring
  · have big : ((m * (L₀ * k) : ℕ) : ℝ) ≤ (M + 1) * Real.exp ((θ + ε) * S) := by
      have ex : Real.exp ((θ + ε) * S) = Real.exp (θ * S) * Real.exp (ε * S) := by rw [← Real.exp_add]; congr 1; ring
      have g := mul_le_mul mdn (mul_le_mul_of_nonneg_left kdn (Nat.cast_nonneg L₀)) (by positivity) (by positivity)
      rw [ex]; push_cast
      have pos : 0 ≤ Real.exp (θ * S) * Real.exp (ε * S) := by positivity
      rw [hM]; linarith only [g, pos]
    have g := Handoff.error (S := S) (Lr := ((m * (L₀ * k) : ℕ) : ℝ)) (M := M) (κ := κ) (e := e) (θ := θ + ε) K0 q0 M0 s0 (Nat.cast_nonneg _) big e2 hv
    rw [ae]
    have c : ((1000 * (m * (L₀ * k)) : ℕ) : ℝ) = 1000 * ((m * (L₀ * k) : ℕ) : ℝ) := by push_cast; ring
    rw [c]; exact g

end YMGap.Erosion
end
#print axioms YMGap.Erosion.size

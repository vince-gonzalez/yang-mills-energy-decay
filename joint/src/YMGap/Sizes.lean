import YMGap.Tempo

/-! # The size to hand over

At the rate `ρ` with `q (2 b ρ - 1) < κ`, one size `L` at mesh `a` is large enough for the climb at all periods, and the error `K a^κ (1000 a L)^q` is small for fine meshes. -/

set_option autoImplicit false
noncomputable section
open YangMills YangMills.Wilson
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Handoff

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- The same physical size at a finer mesh. -/
lemma finer {run : Construction g} (hR : run.Realizes B) {N M : ℕ} (h : N ≤ M) {s : ℕ} (hs : 256 ≤ s) :
    ∃ t : ℕ, 256 ≤ t ∧ run.family.mesh M * t = run.family.mesh N * s := by
  have d : (run.family.denominator N).val ∣ (run.family.denominator M).val := by
    induction M, h using Nat.le_induction with
    | base => exact dvd_rfl
    | succ M _ ih => exact ih.trans (hR.1.divides M)
  obtain ⟨k, hk⟩ := d
  have p0 := (run.family.denominator N).pos
  have p1 := (run.family.denominator M).pos
  have k0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with z | z
    · rw [z, mul_zero] at hk; exact absurd hk p1.ne'
    · exact z
  refine ⟨s * k, hs.trans (Nat.le_mul_of_pos_right s k0), ?_⟩
  have a0 : ((run.family.denominator N).val : ℝ) ≠ 0 := by exact_mod_cast p0.ne'
  have a1 : (k : ℝ) ≠ 0 := by exact_mod_cast k0.ne'
  simp only [WilsonFamily.mesh, hk]
  push_cast
  field_simp

lemma tail (A : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ S : ℝ in atTop, A * Real.exp (-(e * S)) ≤ 0.05 := by
  have h : Tendsto (fun S : ℝ => A * Real.exp (-(e * S))) atTop (𝓝 (A * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop he)).const_mul A
  rw [mul_zero] at h
  exact (h.eventually_lt_const (by norm_num)).mono fun _ h => h.le

lemma error {K q M S Lr κ e θ : ℝ} (K0 : 0 ≤ K) (q0 : 0 ≤ q) (M0 : 0 < M) (s0 : 0 ≤ S) (L0 : 0 ≤ Lr) (dn : Lr ≤ (M + 1) * Real.exp (θ * S)) (e2 : q * (θ - 1) ≤ κ - e / 2)
    (hv : K * (1000 * (M + 1)) ^ q * Real.exp (-(e / 2 * S)) ≤ 0.05) : K * Real.exp (-S) ^ κ * (Real.exp (-S) * (1000 * Lr)) ^ q ≤ 0.05 := by
  have C0 : 0 ≤ 1000 * (M + 1) := by linarith
  have g1 : Real.exp (-S) * (1000 * Lr) ≤ 1000 * (M + 1) * Real.exp ((θ - 1) * S) := by
    have h : Real.exp ((θ - 1) * S) = Real.exp (-S) * Real.exp (θ * S) := by rw [← Real.exp_add]; congr 1; ring
    rw [h]
    have := mul_le_mul_of_nonneg_left dn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) (Real.exp_pos (-S)).le)
    linarith only [this]
  have g2 := Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) L0)) g1 q0
  rw [Real.mul_rpow C0 (Real.exp_pos _).le, ← Real.exp_mul] at g2
  have g3 : Real.exp (-S) ^ κ = Real.exp (-S * κ) := (Real.exp_mul _ _).symm
  have g4 : Real.exp (-S * κ) * Real.exp ((θ - 1) * S * q) ≤ Real.exp (-(e / 2 * S)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right e2 s0
    linarith only [this]
  have c0 : 0 ≤ (1000 * (M + 1)) ^ q := Real.rpow_nonneg C0 _
  rw [g3]
  calc _ ≤ K * Real.exp (-S * κ) * ((1000 * (M + 1)) ^ q * Real.exp ((θ - 1) * S * q)) := mul_le_mul_of_nonneg_left g2 (mul_nonneg K0 (Real.exp_pos _).le)
    _ = K * (1000 * (M + 1)) ^ q * (Real.exp (-S * κ) * Real.exp ((θ - 1) * S * q)) := by ring
    _ ≤ K * (1000 * (M + 1)) ^ q * Real.exp (-(e / 2 * S)) := mul_le_mul_of_nonneg_left g4 (mul_nonneg K0 c0)
    _ ≤ 0.05 := hv

lemma size {run : Construction g} (hR : run.Realizes B) {b₀ x₁ ρ c K κ q : ℝ} {R r : ℝ → ℝ} (L₀ : ℕ) (hL₀ : 256 ≤ L₀) (dR : ∀ x, x₁ ≤ x → HasDerivAt R (r x) x)
    (hr : ∀ x, x₁ ≤ x → r x ≤ ρ) (hρ : 1 ≤ ρ * (2 * wilsonOneLoop B)) (K0 : 0 ≤ K) (q0 : 0 ≤ q) (hq : q * (ρ * (2 * wilsonOneLoop B) - 1) < κ) :
    ∀ᶠ N in atTop, ∃ L : ℕ, L₀ ≤ L ∧ 1 ≤ run.family.mesh N * (1000 * L : ℕ) ∧
      (∀ p, 100 * L₀ * ((1.7 + c) ^ 2 * Real.exp (R (run.family.beta N p) - R b₀) + 1) ≤ L) ∧
      K * run.family.mesh N ^ κ * (run.family.mesh N * (1000 * L : ℕ)) ^ q ≤ 0.05 := by
  obtain ⟨b, h⟩ := SpeedLock.law hR
  have ρ0 : 0 < ρ := by by_contra hh; nlinarith
  set e := κ - q * (ρ * (2 * wilsonOneLoop B) - 1) with he
  have e0 : 0 < e := by linarith
  set ε := e / (2 * (q * ρ + 1)) with hε
  have p0 : 0 < q * ρ + 1 := by positivity
  have ε0 : 0 < ε := by positivity
  have e1 : q * (ρ * ε) ≤ e / 2 := by
    have : ε * (2 * (q * ρ + 1)) = e := div_mul_cancel₀ _ (by positivity)
    nlinarith
  set θ := ρ * (2 * wilsonOneLoop B + ε) with hθ
  have θ1 : 1 ≤ θ := by rw [hθ, mul_add]; nlinarith [mul_pos ρ0 ε0]
  have e2 : q * (θ - 1) ≤ κ - e / 2 := by rw [hθ, he]; nlinarith only [e1, he]
  set D := R x₁ - ρ * x₁ - R b₀ with hD
  set M := 100 * (L₀ : ℝ) * ((1.7 + c) ^ 2 * Real.exp D + 1) with hM
  have l0 : (256 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
  have M1 : (L₀ : ℝ) ≤ M := by
    have : 0 ≤ (1.7 + c) ^ 2 * Real.exp D := by positivity
    rw [hM]; nlinarith
  have M0 : 0 < M := by linarith
  have ev := (SpeedLock.scale_top run).eventually (tail (K * (1000 * (M + 1)) ^ q) (half_pos e0))
  filter_upwards [h ε ε0, SpeedLock.beta_large hR x₁, (SpeedLock.scale_top run).eventually_ge_atTop 0, ev] with N h hx s0 hv
  set S := SpeedLock.scale run N with hS
  have t1 : 1 ≤ Real.exp (θ * S) := Real.one_le_exp (mul_nonneg (by linarith) s0)
  have up := Nat.le_ceil (M * Real.exp (θ * S))
  have dn : ((⌈M * Real.exp (θ * S)⌉₊ : ℕ) : ℝ) ≤ (M + 1) * Real.exp (θ * S) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ M * Real.exp (θ * S))).le
    nlinarith
  set L := ⌈M * Real.exp (θ * S)⌉₊ with hL
  have a0 := SpeedLock.mesh_pos run N
  have ae : run.family.mesh N = Real.exp (-S) := SpeedLock.mesh_eq run N
  have big : L₀ ≤ L := by
    have : (L₀ : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  refine ⟨L, big, ?_, fun p => ?_, ?_⟩
  · push_cast
    have g1 : Real.exp S ≤ Real.exp (θ * S) := Real.exp_le_exp.2 (by nlinarith)
    have g2 : Real.exp S ≤ L := by nlinarith
    have g3 : Real.exp (-S) * Real.exp S = 1 := by rw [← Real.exp_add]; simp
    rw [ae]
    nlinarith [Real.exp_pos (-S), mul_le_mul_of_nonneg_left g2 (Real.exp_pos (-S)).le]
  · have g1 : ρ * x₁ - R x₁ ≤ ρ * run.family.beta N p - R (run.family.beta N p) :=
      Scale.grows (b₀ := x₁) (R := fun x => ρ * x - R x) (r := fun x => ρ - r x)
        (fun x hx _ => (((hasDerivAt_id' x).const_mul ρ).fun_sub (dR x hx)).congr_deriv (by ring)) (fun x hx _ => sub_nonneg.2 (hr x hx)) le_rfl (hx p)
    have g2 : ρ * run.family.beta N p ≤ θ * S := by
      rw [hθ, mul_assoc]; exact mul_le_mul_of_nonneg_left (h p).2 ρ0.le
    have g3 : Real.exp (R (run.family.beta N p) - R b₀) ≤ Real.exp D * Real.exp (θ * S) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by rw [hD]; linarith)
    refine le_trans ?_ up
    have g4 := mul_le_mul_of_nonneg_left g3 (sq_nonneg (1.7 + c))
    calc 100 * (L₀ : ℝ) * ((1.7 + c) ^ 2 * Real.exp (R (run.family.beta N p) - R b₀) + 1)
        ≤ 100 * (L₀ : ℝ) * ((1.7 + c) ^ 2 * (Real.exp D * Real.exp (θ * S)) + Real.exp (θ * S)) :=
          mul_le_mul_of_nonneg_left (add_le_add g4 t1) (by positivity)
      _ = M * Real.exp (θ * S) := by rw [hM]; ring
  · have g := error (S := S) (Lr := (L : ℝ)) (M := M) (κ := κ) (e := e) K0 q0 M0 s0 (Nat.cast_nonneg _) dn e2 hv
    rw [ae]; push_cast; exact g

end YMGap.Handoff
end
#print axioms YMGap.Handoff.finer
#print axioms YMGap.Handoff.size

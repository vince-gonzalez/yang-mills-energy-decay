import YMGap.Deep
import YMGap.Idle

/-! # One step of SU(2) is local at weak coupling

The torus with even sides has the parities and the double cover that the Deep Theorem needs. The number of the frozen box with side `L` therefore tends to a Gaussian number, which is exponentially small in `L`. So for every `g > 0` there is one `L ≥ 256` such that the frozen box of SU(2) with `γ = g β` passes the box test at all large `β` (`weak_pass`), and one block step is local there without a hypothesis (`weak_local`). -/

set_option autoImplicit false
open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
open YangMillsMassGap.G5A.UGroup (su2)
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace YMGap.Weak
open YMGap.Tree YMGap.Form YMGap.Frozen YMGap.Deep Chess
open YMGap.Gauss (gs)

/-! ## The torus -/

/-- All sides are even. -/
class Even4 (N : Fin 4 → ℕ) : Prop where
  two : ∀ ν, 2 ∣ N ν

lemma ev_cast {n : ℕ} [NeZero n] (h : 2 ∣ n) (z : ZMod n) : ev z ↔ ZMod.castHom h (ZMod 2) z = 0 := by
  unfold ev
  have e : ZMod.castHom h (ZMod 2) z = ((z.val : ℕ) : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  rw [e, ZMod.natCast_eq_zero_iff]; omega

lemma ev_succ {n : ℕ} [NeZero n] (h : 2 ∣ n) (z : ZMod n) : ev (z + 1) ↔ ¬ ev z := by
  rw [ev_cast h, ev_cast h, map_add, map_one]
  generalize ZMod.castHom h (ZMod 2) z = w
  revert w; decide

instance chessTorus (N : Fin 4 → ℕ) [∀ ν, NeZero (N ν)] [Even4 N] : Chess (QTorus N) where
  back x μ := fun ν => x ν - if ν = μ then 1 else 0
  back_shift x μ := by funext ν; rw [shift_qtorus]; simp [qshift]
  shift_back x μ := by funext ν; rw [shift_qtorus]; simp [qshift]
  odd x μ := decide (¬ ev (x μ))
  odd_shift x μ ν := by
    rw [shift_qtorus]
    by_cases h : ν = μ
    · have e : qshift x μ ν = x ν + 1 := by simp [qshift, h]
      rw [if_pos h, e]
      by_cases q : ev (x ν)
      · have : ¬ ev (x ν + 1) := fun r => (ev_succ (Even4.two ν) (x ν)).1 r q
        simp [q, this]
      · have : ev (x ν + 1) := (ev_succ (Even4.two ν) (x ν)).2 q
        simp [q, this]
    · have e : qshift x μ ν = x ν := by simp [qshift, h]
      rw [if_neg h, e]

lemma corner_iff {N : Fin 4 → ℕ} [∀ ν, NeZero (N ν)] [Even4 N] (x : QTorus N) : corners N x ↔ corner x := by
  unfold corners corner
  refine forall_congr' fun ν => ?_
  show _ ↔ decide (¬ ev (x ν)) = false
  simp

/-- **The torus of twice the length covers the torus twice.** -/
def double {N N' : Fin 4 → ℕ} [∀ ν, NeZero (N ν)] [∀ ν, NeZero (N' ν)] [Even4 N] [Even4 N'] (h0 : N' 0 = 2 * N 0) (h : ∀ ν, ν ≠ 0 → N' ν = N ν) : Cover (QTorus N) (QTorus N') (N 0) :=
  have dv : ∀ ν, N ν ∣ N' ν := fun ν => by
    by_cases q : ν = 0
    · subst q; exact ⟨2, by rw [h0]; ring⟩
    · rw [h ν q]
  have z0 : ((N 0 : ℕ) : ZMod (N' 0)) + ((N 0 : ℕ) : ZMod (N' 0)) = 0 := by
    have : ((2 * N 0 : ℕ) : ZMod (N' 0)) = 0 := by rw [← h0]; exact ZMod.natCast_self _
    push_cast at this; linear_combination this
  have n0 : ((N 0 : ℕ) : ZMod (N' 0)) ≠ 0 := fun q => by
    rw [ZMod.natCast_eq_zero_iff, h0] at q
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (N 0))) q
    have := Nat.pos_of_ne_zero (NeZero.ne (N 0))
    omega
  have pe : ∀ ν (z : ZMod (N' ν)), ev (ZMod.castHom (dv ν) (ZMod (N ν)) z) ↔ ev z := fun ν z => by
    rw [ev_cast (Even4.two ν), ev_cast (Even4.two ν)]
    have : (ZMod.castHom (Even4.two (N := N) ν) (ZMod 2)).comp (ZMod.castHom (dv ν) (ZMod (N ν))) = ZMod.castHom (Even4.two (N := N') ν) (ZMod 2) := Subsingleton.elim _ _
    rw [← this]; rfl
  { π := fun y ν => ZMod.castHom (dv ν) (ZMod (N ν)) (y ν)
    σ := fun y ν => y ν + if ν = 0 then ((N 0 : ℕ) : ZMod (N' ν)) else 0
    τ := fun y => ZMod.castHom (by rw [h0] : 2 * N 0 ∣ N' 0) (ZMod (2 * N 0)) (y 0)
    πs := fun y μ => by
      funext ν
      rw [shift_qtorus, shift_qtorus]
      show ZMod.castHom (dv ν) (ZMod (N ν)) (y ν + _) = ZMod.castHom (dv ν) (ZMod (N ν)) (y ν) + _
      rw [map_add]
      split_ifs
      · rw [map_one]
      · rw [map_zero]
    πo := fun y μ => by
      show decide (¬ ev (ZMod.castHom (dv μ) (ZMod (N μ)) (y μ))) = decide (¬ ev (y μ))
      simp only [pe]
    σs := fun y μ => by
      funext ν
      rw [shift_qtorus, shift_qtorus]
      show y ν + _ + _ = y ν + _ + _
      ring
    σo := fun y μ => by
      show decide (¬ ev (y μ + _)) = decide (¬ ev (y μ))
      have : ev (y μ + if μ = 0 then ((N 0 : ℕ) : ZMod (N' μ)) else 0) ↔ ev (y μ) := by
        rw [ev_cast (Even4.two μ), ev_cast (Even4.two μ), map_add]
        split_ifs with q
        · rw [map_natCast, (ZMod.natCast_eq_zero_iff (N 0) 2).2 (Even4.two 0), add_zero]
        · rw [map_zero, add_zero]
      simp only [this]
    σσ := fun y => by
      funext ν
      show y ν + _ + _ = y ν
      by_cases q : ν = 0
      · subst q; rw [if_pos rfl, add_assoc, z0, add_zero]
      · rw [if_neg q, add_zero, add_zero]
    πσ := fun y => by
      funext ν
      show ZMod.castHom (dv ν) (ZMod (N ν)) (y ν + _) = ZMod.castHom (dv ν) (ZMod (N ν)) (y ν)
      rw [map_add]
      by_cases q : ν = 0
      · subst q; rw [if_pos rfl, map_natCast, ZMod.natCast_self, add_zero]
      · rw [if_neg q, map_zero, add_zero]
    ne := fun y q => by
      have := congrFun q 0
      have a : y 0 + ((N 0 : ℕ) : ZMod (N' 0)) = y 0 := this
      exact n0 (by linear_combination a)
    fib := fun y z q => by
      have val : ∀ ν, N ν ∣ (z ν - y ν).val := fun ν => by
        have a : ZMod.castHom (dv ν) (ZMod (N ν)) (z ν - y ν) = 0 := by rw [map_sub]; exact sub_eq_zero.2 (congrFun q ν).symm
        rw [← ZMod.natCast_zmod_val (z ν - y ν), map_natCast, ZMod.natCast_eq_zero_iff] at a; exact a
      have side : ∀ ν, ν ≠ 0 → z ν = y ν := fun ν hν => by
        have a := ZMod.val_lt (z ν - y ν)
        have b := val ν
        have c : (z ν - y ν).val = 0 := Nat.eq_zero_of_dvd_of_lt b (by have := h ν hν; omega)
        exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 c)
      have a := ZMod.val_lt (z 0 - y 0)
      obtain ⟨k, hk⟩ := val 0
      have p : 0 < N 0 := Nat.pos_of_ne_zero (NeZero.ne (N 0))
      have k2 : k < 2 := by
        by_contra r
        push Not at r
        have := Nat.mul_le_mul_left (N 0) r
        omega
      interval_cases k
      · left
        funext ν
        by_cases r : ν = 0
        · subst r; exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (by omega))
        · exact side ν r
      · right
        funext ν
        show z ν = y ν + _
        by_cases r : ν = 0
        · subst r
          rw [if_pos rfl]
          have e : z 0 - y 0 = ((N 0 : ℕ) : ZMod (N' 0)) := by rw [← ZMod.natCast_zmod_val (z 0 - y 0), hk, mul_one]
          linear_combination e
        · rw [if_neg r, add_zero]; exact side ν r
    sur := fun x => ⟨fun ν => (((x ν).val : ℕ) : ZMod (N' ν)), funext fun ν => by
      show ZMod.castHom (dv ν) (ZMod (N ν)) (((x ν).val : ℕ) : ZMod (N' ν)) = x ν
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
    τσ := fun y => by
      show ZMod.castHom _ (ZMod (2 * N 0)) (y 0 + _) = _
      rw [map_add, if_pos rfl, map_natCast]
    τs := fun y μ => by
      rw [shift_qtorus]
      show ZMod.castHom _ (ZMod (2 * N 0)) (y 0 + _) = _ ∨ ZMod.castHom _ (ZMod (2 * N 0)) (y 0 + _) = _
      by_cases q : (0 : Fin 4) = μ
      · right; rw [map_add, if_pos q, map_one]
      · left; rw [map_add, if_neg q, map_zero, add_zero] }

/-! ## The theorem -/

/-- The sides of the box with side `L`. -/
def half (L : ℕ) : Fin 4 → ℕ := ![L * 2 * 2, 2 * L * 2 * 2, 2 * L * 2 * 2, 2 * L * 2 * 2]
def full (L : ℕ) : Fin 4 → ℕ := ![2 * L * 2 * 2, 2 * L * 2 * 2, 2 * L * 2 * 2, 2 * L * 2 * 2]

/-- The Gaussian number of the box with side `L` is below this. -/
def tail (g : ℝ) (L : ℕ) : ℝ := 49152 * (L : ℝ) ^ 4 * ((1 - (kap g)⁻¹ / cap g) ^ (2 * L) / ((kap g)⁻¹ / cap g))

lemma ratio {g : ℝ} (g0 : 0 < g) : 0 < (kap g)⁻¹ / cap g ∧ (kap g)⁻¹ / cap g < 1 := by
  have c : 1 < cap g := by unfold cap; linarith
  have k : 1 ≤ kap g := by
    unfold kap; have : 0 < 1 / g := by positivity
    linarith
  have k' : (kap g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ k
  exact ⟨div_pos (inv_pos.2 (kap_pos g0)) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

lemma tail_lim {g : ℝ} (g0 : 0 < g) : Tendsto (tail g) atTop (𝓝 0) := by
  obtain ⟨r0, r1⟩ := ratio g0
  set r := (kap g)⁻¹ / cap g with hr
  have a := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := (1 - r) ^ 2) (by rw [abs_of_nonneg (by positivity)]; nlinarith)
  have b := a.const_mul (49152 / r)
  rw [mul_zero] at b
  refine b.congr fun L => ?_
  unfold tail
  rw [← hr, pow_mul]; ring

/-- For large `β` the number of the frozen box is close to the Gaussian number. -/
theorem number_lim {g : ℝ} (g0 : 0 < g) {L : ℕ} (hL : 1 ≤ L) : ∀ ε > 0, ∀ᶠ β in atTop, Syl.A4 (Zf su2 β (g * β)) L (2 * L) (2 * L) (2 * L) < tail g L + ε := by
  haveI z1 : ∀ ν, NeZero (half L ν) := fun ν => ⟨by fin_cases ν <;> simp [half] <;> omega⟩
  haveI z2 : ∀ ν, NeZero (full L ν) := fun ν => ⟨by fin_cases ν <;> simp [full] <;> omega⟩
  haveI e1 : Even4 (half L) := ⟨fun ν => by fin_cases ν <;> exact Dvd.intro_left _ rfl⟩
  haveI e2 : Even4 (full L) := ⟨fun ν => by fin_cases ν <;> exact Dvd.intro_left _ rfl⟩
  have C : Cover (QTorus (half L)) (QTorus (full L)) (L * 2 * 2) :=
    double (N := half L) (N' := full L) (by show 2 * L * 2 * 2 = 2 * (L * 2 * 2); ring) fun ν hν => by
      fin_cases ν
      · exact absurd rfl hν
      · rfl
      · rfl
      · rfl
  have sm := gauss_small C g0 (n := 2 * L - 1) (by omega)
  have cd : (Fintype.card (Link (QTorus (half L)) × Fin 3) : ℝ) = 24576 * (L : ℝ) ^ 4 := by
    rw [Fintype.card_prod, card_link, Fintype.card_pi, Fin.prod_univ_four]
    simp only [ZMod.card, Fintype.card_fin]
    show ((4 * (L * 2 * 2 * (2 * L * 2 * 2) * (2 * L * 2 * 2) * (2 * L * 2 * 2)) * 3 : ℕ) : ℝ) = _
    push_cast
    ring
  rw [cd, show 2 * L - 1 + 1 = 2 * L by omega] at sm
  have sm' : 2 * Real.log (gs (op (X := QTorus (half L)) g)) - Real.log (gs (op (X := QTorus (full L)) g)) ≤ tail g L := by
    refine (le_abs_self _).trans (sm.trans_eq ?_)
    unfold tail; ring
  intro ε ε0
  have t := (deep C g0).eventually_lt_const (show _ < tail g L + ε by linarith)
  filter_upwards [t] with β hβ
  have q : ∀ (N : Fin 4 → ℕ) [∀ ν, NeZero (N ν)] [Even4 N], Fq su2 β (g * β) N = frz su2 β (g * β) (corner (X := QTorus N)) := fun N _ _ => by
    rw [Fq_eq]
    exact frz_iso (Equiv.refl _) (Equiv.refl _) (fun _ _ => rfl) (fun x => corner_iff x) β (g * β)
  show 2 * Real.log (Fq su2 β (g * β) (half L)) - Real.log (Fq su2 β (g * β) (full L)) < _
  rw [q, q]; exact hβ

/-- **The Weak Coupling Theorem for one frozen step.** For every `g > 0` there is one size `L ≥ 256` such that the frozen box of SU(2) with `γ = g β` passes the box test at all large `β`. -/
theorem weak_pass {g : ℝ} (g0 : 0 < g) : ∃ L ≥ 256, ∃ β₀, ∀ β ≥ β₀, Syl.A4 (Zf su2 β (g * β)) L (2 * L) (2 * L) (2 * L) ≤ 0.058 := by
  have a := (tail_lim g0).eventually_lt_const (show (0 : ℝ) < 0.05 by norm_num)
  obtain ⟨L, h1, h2⟩ := (a.and (eventually_ge_atTop 256)).exists
  obtain ⟨β₀, h⟩ := eventually_atTop.1 (number_lim g0 (L := L) (by omega) 0.008 (by norm_num))
  exact ⟨L, h2, β₀, fun β hβ => by have := h β hβ; linarith⟩

/-- **One block step of SU(2) is local at weak coupling, without a hypothesis.** For every `g > 0` there are `L` and `β₀` such that for all `β ≥ β₀`, with the price `γ = g β`, the constants of the first block step in the cubes with `n = 2 S ≥ 4 L` and `2 n` coarse sites per side satisfy `0 ≤ 16 n ^ 4 (v_n - v_2n) ≤ 30 exp(-n / (200 L))`. Neither `L` nor the bound depends on `β`. -/
theorem weak_local {g : ℝ} (g0 : 0 < g) : ∃ L ≥ 256, ∃ β₀, ∀ β ≥ β₀, ∀ {S : ℕ} [NeZero (S * 2)] [NeZero (2 * S * 2)], 2 * L ≤ S →
    0 ≤ 16 * ((S * 2 : ℕ) : ℝ) ^ 4 * (const su2 β (g * β) (S * 2) - const su2 β (g * β) (2 * S * 2)) ∧
    16 * ((S * 2 : ℕ) : ℝ) ^ 4 * (const su2 β (g * β) (S * 2) - const su2 β (g * β) (2 * S * 2)) ≤ 30 * Real.exp (-(((S * 2 : ℕ) : ℝ) / (200 * L))) := by
  obtain ⟨L, hL, β₀, h⟩ := weak_pass g0
  exact ⟨L, hL, β₀, fun β hβ S _ _ hS => by
    have k := constant_local (G := su2) β (g * β) hL (h β hβ) hS
    exact ⟨k.1, k.2.1⟩⟩

end YMGap.Weak
end
#print axioms YMGap.Weak.weak_pass
#print axioms YMGap.Weak.weak_local

import YMGap.Side
import YMGap.Thick
import YMGap.Half
import YMGap.Twist

/-! # One box test gives the area law for every cross-section

Suppose the box test holds at one size `L`. Then the cost of a center twist in a plane with sides `T = 2 ^ k * 2400 L` is at most `m n 10 ^ (-4 ^ k)` for every cross-section
with sides `m C` and `n C`, where `C = 4 ^ k * 2400 L`. Here `4 ^ k = (T / 2400 L) ^ 2`. So the rate of the area law does not depend on the width. -/

set_option autoImplicit false
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Center YMGap.Surface YMGap.Side Syl
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.FullWidth

/-- The number at twice the time is at most of the order of the square. -/
lemma tail_sq {f : ℕ → ℝ} (h : Spec f) {t : ℕ} (ht : 2 ≤ t) (hA : Af f t ≤ 1) : Af f (2 * t) ≤ 8 * Af f t ^ 2 := by
  classical
  have A0 : 0 ≤ Af f t := by rw [h.A_eq ht]; exact neg_nonneg.2 (Real.log_nonpos (h.P_pos ht).le (h.P_le_one ht))
  obtain ⟨ι, r, j, top, tp, r0, r1, rj, hs⟩ := Half.ratios h
  have u := Half.le_exp h tp r0 r1 hs ht
  set a := f t / top ^ t with ha
  have a1 : 1 ≤ a := by have := le_hasSum (hs t ht) j (fun k _ => pow_nonneg (r0 k) _); rwa [rj, one_pow] at this
  have b : f (2 * t) / top ^ (2 * t) ≤ (a - 1) * a + (1 - (a - 1)) := by
    refine hasSum_le (fun i => ?_) (hs _ (by omega)) (((hs t ht).mul_left (a - 1)).add (hasSum_ite_eq j (1 - (a - 1))))
    by_cases hi : i = j
    · simp [hi, rj]
    · have two := sum_le_hasSum {j, i} (fun k _ => pow_nonneg (r0 k) t) (hs t ht)
      rw [Finset.sum_pair (Ne.symm hi), rj, one_pow] at two
      simp only [hi, if_false, add_zero]
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (r0 i) t)
  have e : a - 1 ≤ 2 * Af f t := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := Af f t) (by rw [abs_of_nonneg A0]; exact hA))).2
    nlinarith
  have c : 1 ≤ f (2 * (2 * t)) / top ^ (2 * (2 * t)) := by
    have := le_hasSum (hs (2 * (2 * t)) (by omega)) j (fun k _ => pow_nonneg (r0 k) _); rwa [rj, one_pow] at this
  have p : 0 < f (2 * t) / top ^ (2 * t) := div_pos (h.pos (by omega)) (by positivity)
  rw [Half.number_eq h tp (show 2 ≤ 2 * t by omega)]
  have l1 := Real.log_le_sub_one_of_pos p
  have l2 := Real.log_nonneg c
  have q : (a - 1) ^ 2 ≤ (2 * Af f t) ^ 2 := pow_le_pow_left₀ (by linarith) e 2
  nlinarith

lemma number_nonneg {f : ℕ → ℝ} (h : Spec f) {t : ℕ} (ht : 2 ≤ t) : Real.log (f (2 * t)) ≤ 2 * Real.log (f t) := by
  have : 0 ≤ Af f t := by rw [h.A_eq ht]; exact neg_nonneg.2 (Real.log_nonpos (h.P_pos ht).le (h.P_le_one ht))
  unfold Af at this; linarith

lemma grow_log {f : ℕ → ℝ} (h : Spec f) {t : ℕ} (ht : 2 ≤ t) {m : ℕ} (hm : 1 ≤ m) : m * (Real.log (f (2 * t)) - Real.log (f t)) ≤ Real.log (f (m * t)) := by
  have p := h.pos ht; have q := h.pos (show 2 ≤ 2 * t by omega)
  rw [← Real.log_div q.ne' p.ne', ← Real.log_pow]
  exact Real.log_le_log (by positivity) (Area.grow h ht hm)

lemma cap_log {f : ℕ → ℝ} (h : Spec f) {t : ℕ} (ht : 2 ≤ t) {m : ℕ} (hm : 1 ≤ m) : Real.log (f (m * t)) ≤ m * Real.log (f t) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (h.pos (ht.trans (Nat.le_mul_of_pos_left t hm))) (Area.cap h ht hm)

/-- The cost in logarithms from a lower bound of the share. -/
lemma cost_of_share {X Y y : ℝ} (hX : 0 < X) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 2) (h : (1 - y) * X ≤ Y) : Real.log X - Real.log Y ≤ 2 * y := by
  have p : 0 < 1 - y := by linarith
  have a := Real.log_le_log (mul_pos p hX) h
  rw [Real.log_mul p.ne' hX.ne'] at a
  have b := Real.one_sub_inv_le_log_of_pos p
  have c : (1 - y)⁻¹ ≤ 1 + 2 * y := by rw [inv_le_iff_one_le_mul₀ p]; nlinarith
  linarith

variable {dG : ℕ} {G : UGroup dG} {β : ℝ} {z : G.carrier}

/-- The untwisted box with four sides. -/
abbrev zb (G : UGroup dG) (β : ℝ) (t r c d : ℕ) : ℝ := SylWilson.Zw G β t r c d

/-- The twisted box with four sides. -/
abbrev wb (β : ℝ) (z : G.carrier) (t r c d : ℕ) : ℝ := twZ β z ![t, r, c, d]

variable (hβ : 0 ≤ β) (hz : ∀ g, z * g = g * z) (z2 : z * z = 1)

include hβ in
lemma zpos {t r c d : ℕ} (ht : 2 ≤ t) (hr : 2 ≤ r) (hc : 2 ≤ c) (hd : 2 ≤ d) : 0 < zb G β t r c d := ((SylWilson.symSpec G hβ).spec r c d hr hc hd).pos ht

include hβ hz z2 in
lemma wpos {t r c d : ℕ} (ht : 2 ≤ t) (hr : 2 ≤ r) (hc : 2 ≤ c) (hd : 2 ≤ d) : 0 < wb β z t r c d := (spec_across hz z2 hβ ht hr hd).pos hc

include hβ hz z2 in
lemma wle {t r c d : ℕ} (e : Even t) (ht : 2 ≤ t) (hr : 2 ≤ r) (hc : 2 ≤ c) (hd : 2 ≤ d) : wb β z t r c d ≤ zb G β t r c d := by
  have := toll_pos hz z2 hβ hc hd t r e ht hr
  exact sub_nonneg.1 this

include hβ hz z2 in
lemma plane_step {t r c d : ℕ} (e : Even t) (ht : 2 ≤ t) (hr : 2 ≤ r) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hA : 2 * Real.log (zb G β t r c d) - Real.log (zb G β (2 * t) r c d) ≤ 1 / 2) (hF : Real.log (zb G β t r c d) - Real.log (wb β z t r c d) ≤ 1 / 4) :
    Real.log (zb G β (2 * t) r c d) - Real.log (wb β z (2 * t) r c d) ≤ 2 * (Real.log (zb G β t r c d) - Real.log (wb β z t r c d)) ^ 2 := by
  have s : zb G β (2 * t) r c d - wb β z (2 * t) r c d ≤ (zb G β t r c d - wb β z t r c d) ^ 2 / 2 := toll_sq hz z2 hβ hc hd t r e ht hr
  have le := wle hβ hz z2 e ht hr hc hd
  have X0 := zpos (G := G) hβ ht hr hc hd
  have X20 := zpos (G := G) hβ (show 2 ≤ 2 * t by omega) hr hc hd
  have Y0 := wpos hβ hz z2 ht hr hc hd
  set X := zb G β t r c d
  set X2 := zb G β (2 * t) r c d
  set Y := wb β z t r c d
  set F := Real.log X - Real.log Y with hFdef
  have F0 : 0 ≤ F := sub_nonneg.2 (Real.log_le_log Y0 le)
  have a : X - Y ≤ F * X := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos X0 Y0)
    rw [Real.log_div X0.ne' Y0.ne', inv_div] at h1
    have : (1 - Y / X) * X = X - Y := by field_simp
    nlinarith
  have b : X ^ 2 ≤ 2 * X2 := by
    have h1 : X ^ 2 = Real.exp (2 * Real.log X - Real.log X2) * X2 := by
      rw [Real.exp_sub, Real.exp_log X20, show 2 * Real.log X = Real.log X + Real.log X by ring, Real.exp_add, Real.exp_log X0]; field_simp
    have h2 : Real.exp (2 * Real.log X - Real.log X2) ≤ 2 := by
      have := Real.exp_le_exp.2 hA
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := (1 / 2 : ℝ)) (by norm_num [abs_of_pos]))).2
      norm_num at h3 ⊢; linarith
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 X20.le
  have c' : (X - Y) ^ 2 ≤ (F * X) ^ 2 := pow_le_pow_left₀ (by linarith) a 2
  have g : (1 - F ^ 2) * X2 ≤ wb β z (2 * t) r c d := by nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg F)]
  exact cost_of_share X20 (sq_nonneg F) (by nlinarith) g

include hβ hz z2 in
lemma free_step {t r c d : ℕ} (e : Even t) (ht : 2 ≤ t) (hr : 2 ≤ r) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hA : 2 * Real.log (zb G β t r c d) - Real.log (zb G β (2 * t) r c d) ≤ 1 / 8) :
    Real.log (zb G β t r c d) - Real.log (wb β z t r c d) ≤ 4 * (2 * Real.log (zb G β t r c d) - Real.log (zb G β (2 * t) r c d)) := by
  have := sides hr hc hd
  have A0 : Real.log (zb G β (2 * t) r c d) ≤ 2 * Real.log (zb G β t r c d) := number_nonneg ((SylWilson.symSpec G hβ).spec r c d hr hc hd) ht
  have X0 := zpos (G := G) hβ ht hr hc hd
  obtain ⟨k, hk⟩ := e
  obtain ⟨n, rfl⟩ : ∃ n, t = 2 * (n + 1) := ⟨k - 1, by omega⟩
  have b := Twist.twist_bound (S := ![r, c, d]) hβ (center_pres 0 z) (center_kernel hz 0) n
  have e1 : partitionG G (Site := RTorus (2 * (n + 1)) ![r, c, d]) β = zb G β (2 * (n + 1)) r c d := partition_rtorus_eq_Zq β
  have e2 : partitionG G (Site := RTorus (4 * (n + 1)) ![r, c, d]) β = zb G β (2 * (2 * (n + 1))) r c d := by
    rw [show 2 * (2 * (n + 1)) = 4 * (n + 1) by ring]; exact partition_rtorus_eq_Zq β
  have e3 : ∫ x, kpowG G β (n + 1 + n) (x, center 0 z x) ∂(sHaarG G (S := ![r, c, d])) = wb β z (2 * (n + 1)) r c d := by
    show _ = twZ β z ![2 * (n + 1), r, c, d]
    rw [show 2 * (n + 1) = n + 1 + n + 1 by omega, vec_cons_eq, twZ_slices hz z2, Loop.flux_trace hz hβ]
  unfold Exchange.number at b
  rw [e1, e2, e3] at b
  set A := 2 * Real.log (zb G β (2 * (n + 1)) r c d) - Real.log (zb G β (2 * (2 * (n + 1))) r c d) with hAd
  have g : (1 - 2 * A) * zb G β (2 * (n + 1)) r c d ≤ wb β z (2 * (n + 1)) r c d := by
    refine (mul_le_mul_of_nonneg_right ?_ X0.le).trans b
    linarith [Real.add_one_le_exp (-A)]
  have := cost_of_share X0 (by linarith) (by linarith) g
  linarith

/-- The box test at `L` gives the purity of all larger boxes. -/
lemma inv_all {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (hZ : SymSpec Z) {L : ℕ} (hL : 256 ≤ L) (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.058) {s : ℕ} (hs : L ≤ s) : Inv Z L s := by
  induction s, hs using Nat.le_induction with
  | base => exact inv_base hZ hL h0
  | succ s hs ih => exact inv_step hZ (by omega) hs (by omega) ih

/-- The rate of the purity. -/
def eta : ℝ := 2 * Real.exp (-24)

lemma eta_pos : 0 < eta := by unfold eta; positivity

lemma eta_le : eta ≤ 1 / 10 ^ 10 := by
  have h : (2.7 : ℝ) ^ 24 ≤ Real.exp 24 := by
    rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 24
  unfold eta
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have : (2 : ℝ) * 10 ^ 10 ≤ (2.7 : ℝ) ^ 24 := by norm_num
  linarith

lemma box_eta {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (hZ : SymSpec Z) {L : ℕ} (hL : 256 ≤ L) (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.058) (i b c d : ℕ) (hb : b ≤ i + 1) (hc : c ≤ i + 1) (hd : d ≤ i + 1) :
    A4 Z (2 ^ i * (2400 * L)) (2 ^ b * (2400 * L)) (2 ^ c * (2400 * L)) (2 ^ d * (2400 * L)) ≤ eta ^ 2 ^ i := by
  have lo : ∀ a, 2 * L ≤ 2 ^ a * (2400 * L) := fun a => (show 2 * L ≤ 2400 * L by omega).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a))
  have hi : ∀ a, a ≤ i + 1 → 2 ^ a * (2400 * L) ≤ 2 * (2 ^ i * (2400 * L)) := fun a ha => by
    have := Nat.mul_le_mul_right (2400 * L) (Nat.pow_le_pow_right two_pos ha)
    rwa [pow_succ, mul_comm (2 ^ i) 2, mul_assoc] at this
  have h := inv_all hZ hL h0 (s := 2 ^ i * (2400 * L)) (by have := lo i; omega) _ _ _ (lo b) (hi b hb) (lo c) (hi c hc) (lo d) (hi d hd)
  refine h.trans ((phi_le_two_mul (Bs_pos _ _).le).trans ?_)
  have L0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have e : Bs L (2 ^ i * (2400 * L)) ≤ Real.exp (-24) ^ 2 ^ i := by
    unfold Bs
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have c1 := cc_pos
    have c2 : 0 ≤ cc / ((2 ^ i * (2400 * L) : ℕ) : ℝ) := by positivity
    have c3 : 0.01 / (L : ℝ) * ((2 ^ i * (2400 * L) : ℕ) : ℝ) = 24 * 2 ^ i := by push_cast; field_simp; norm_num
    have c4 : ((2 ^ i : ℕ) : ℝ) = 2 ^ i := by push_cast; rfl
    rw [c3, c4]; linarith
  unfold eta
  rw [mul_pow]
  have o : (2 : ℝ) ≤ 2 ^ 2 ^ i := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (Nat.one_le_two_pow (n := i))
  exact mul_le_mul o e (Bs_pos _ _).le (by positivity)

include hβ hz z2 in
/-- The lattice satisfies what the recursion uses. -/
lemma data {L : ℕ} (hL : 256 ≤ L) (h0 : A4 (SylWilson.Zw G β) L (2 * L) (2 * L) (2 * L) ≤ 0.058) :
    Thick.Data (fun a b i j => Real.log (zb G β (2 ^ a * (2400 * L)) (2 ^ b * (2400 * L)) (2 ^ i * (2400 * L)) (2 ^ j * (2400 * L))))
      (fun a b i j => Real.log (wb β z (2 ^ a * (2400 * L)) (2 ^ b * (2400 * L)) (2 ^ i * (2400 * L)) (2 ^ j * (2400 * L)))) eta := by
  have hZ := SylWilson.symSpec G hβ
  have g2 : ∀ a, 2 ≤ 2 ^ a * (2400 * L) := fun a => (show 2 ≤ 2400 * L by omega).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a))
  have ev : ∀ a, Even (2 ^ a * (2400 * L)) := fun a => ((show Even 2400 by decide).mul_right L).mul_left _
  have dbl : ∀ a, 2 ^ (a + 1) * (2400 * L) = 2 * (2 ^ a * (2400 * L)) := fun a => by ring
  refine ⟨fun a b i j => ?_, fun a b i j => ?_, fun a b i j => ?_, fun a b i j => ?_, fun a b i j => ?_, fun a b i j => ?_, fun a b i j => ?_, fun a b i j => ?_, fun i b c d hb hc hd => ?_, fun a b i j => ?_, fun a b i j => ?_, fun a b i j => ?_⟩
  · exact congrArg Real.log (hZ.s01 _ _ _ _)
  · exact congrArg Real.log (hZ.s12 _ _ _ _)
  · exact congrArg Real.log (hZ.s23 _ _ _ _)
  · refine congrArg Real.log ?_
    have := toll_symm (β := β) hz z2 (2 ^ i * (2400 * L)) (2 ^ j * (2400 * L)) (2 ^ a * (2400 * L)) (2 ^ b * (2400 * L))
    have s := hZ.s01 (2 ^ a * (2400 * L)) (2 ^ b * (2400 * L)) (2 ^ i * (2400 * L)) (2 ^ j * (2400 * L))
    unfold toll at this
    unfold SylWilson.Zw at s
    linarith
  · exact congrArg Real.log (twZ_cross hz z2 _ _ _ _)
  · exact Real.log_le_log (wpos hβ hz z2 (g2 _) (g2 _) (g2 _) (g2 _)) (wle hβ hz z2 (ev _) (g2 _) (g2 _) (g2 _) (g2 _))
  · simp only [dbl]
    exact number_nonneg (hZ.spec _ _ _ (g2 b) (g2 i) (g2 j)) (g2 a)
  · simp only [dbl]
    exact number_nonneg (spec_across hz z2 hβ (g2 a) (g2 b) (g2 j)) (g2 i)
  · simp only [dbl]
    exact box_eta hZ hL h0 i b c d hb hc hd
  · rw [show i + 2 = i + 1 + 1 from rfl]
    simp only [dbl]
    exact tail_sq (spec_across hz z2 hβ (g2 a) (g2 b) (g2 j)) (g2 i)
  · simp only [dbl]
    exact plane_step hβ hz z2 (ev a) (g2 _) (g2 _) (g2 _) (g2 _)
  · simp only [dbl]
    exact free_step hβ hz z2 (ev a) (g2 _) (g2 _) (g2 _) (g2 _)

include hβ hz z2 in
/-- **The Full-Width Theorem.** If the box test holds at one size `L`, a center twist in a square with side `2 ^ (k + 1) * 2400 L` costs at most `m n 10 ^ (-4 ^ (k + 1))`, for every cross-section with sides `m C`, `n C` and
`C = 4 ^ (k + 1) * 2400 L`. -/
theorem full_width {L : ℕ} (hL : 256 ≤ L) (h0 : A4 (SylWilson.Zw G β) L (2 * L) (2 * L) (2 * L) ≤ 0.058) (k : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Real.exp (-(m * n * (1 / 10) ^ 4 ^ (k + 1))) * ZqG G β ![2 ^ (k + 1) * (2400 * L), 2 ^ (k + 1) * (2400 * L), m * (4 ^ (k + 1) * (2400 * L)), n * (4 ^ (k + 1) * (2400 * L))] ≤
      twZ β z ![2 ^ (k + 1) * (2400 * L), 2 ^ (k + 1) * (2400 * L), m * (4 ^ (k + 1) * (2400 * L)), n * (4 ^ (k + 1) * (2400 * L))] := by
  have D := data (G := G) (z := z) hβ hz z2 hL h0
  have l := D.last eta_pos eta_le k
  have cost1 := D.cost (k + 1) (k + 1) (2 * k + 2) (2 * k + 2)
  have cost2 := D.cost (k + 1) (k + 1) (2 * k + 3) (2 * k + 2)
  have hZ := SylWilson.symSpec G hβ
  have g2 : ∀ a, 2 ≤ 2 ^ a * (2400 * L) := fun a => (show 2 ≤ 2400 * L by omega).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a))
  have c4 : 4 ^ (k + 1) * (2400 * L) = 2 ^ (2 * k + 2) * (2400 * L) := by rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; norm_num
  have c5 : 2 ^ (2 * k + 3) * (2400 * L) = 2 * (2 ^ (2 * k + 2) * (2400 * L)) := by rw [show 2 * k + 3 = 2 * k + 2 + 1 from rfl]; ring
  have hC := g2 (2 * k + 2)
  have hT := g2 (k + 1)
  rw [c4]
  simp only [c5] at l cost1 cost2
  set T := 2 ^ (k + 1) * (2400 * L)
  set C := 2 ^ (2 * k + 2) * (2400 * L)
  have hC2 : 2 ≤ 2 * C := by omega
  have hnC : 2 ≤ n * C := hC.trans (Nat.le_mul_of_pos_left C hn)
  have hmC : 2 ≤ m * C := hC.trans (Nat.le_mul_of_pos_left C hm)
  -- spectra across the plane
  have zc : ∀ d, 2 ≤ d → Spec fun c => zb G β T T c d := fun d hd => by
    have e : (fun c => zb G β T T c d) = fun c => zb G β c T T d := by funext c; exact (hZ.s12 T T c d).trans (hZ.s01 T c T d)
    rw [e]; exact hZ.spec T T d hT hT hd
  have wc : ∀ d, 2 ≤ d → Spec fun c => wb β z T T c d := fun d hd => spec_across hz z2 hβ hT hT hd
  have zs : ∀ c d, zb G β T T c d = zb G β T T d c := fun c d => hZ.s23 T T c d
  have ws : ∀ c d, wb β z T T c d = wb β z T T d c := fun c d => twZ_cross hz z2 T T c d
  have u1 : Real.log (zb G β T T (m * C) (n * C)) ≤ m * Real.log (zb G β T T C (n * C)) := cap_log (zc (n * C) hnC) hC hm
  have u2 : Real.log (zb G β T T (n * C) C) ≤ n * Real.log (zb G β T T C C) := cap_log (zc C hC) hC hn
  have v1 : m * (Real.log (wb β z T T (2 * C) (n * C)) - Real.log (wb β z T T C (n * C))) ≤ Real.log (wb β z T T (m * C) (n * C)) := grow_log (wc (n * C) hnC) hC hm
  have v2 : n * (Real.log (wb β z T T (2 * C) (2 * C)) - Real.log (wb β z T T C (2 * C))) ≤ Real.log (wb β z T T (n * C) (2 * C)) := grow_log (wc (2 * C) hC2) hC hn
  have v3 : Real.log (wb β z T T (n * C) C) ≤ n * Real.log (wb β z T T C C) := cap_log (wc C hC) hC hn
  rw [zs (n * C) C] at u2
  rw [ws (n * C) (2 * C), ws C (2 * C)] at v2
  rw [ws (n * C) C] at v3
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have s1 := mul_le_mul_of_nonneg_left u2 m0
  have s2 := mul_le_mul_of_nonneg_left v2 m0
  have s3 := mul_le_mul_of_nonneg_left v3 m0
  have s4 := mul_le_mul_of_nonneg_left (show Real.log (zb G β T T C C) + Real.log (wb β z T T C C) + Real.log (wb β z T T (2 * C) C) - Real.log (wb β z T T (2 * C) (2 * C)) ≤ (1 / 10) ^ 4 ^ (k + 1) by linarith) (mul_nonneg m0 n0)
  have X0 := zpos (G := G) hβ hT hT hmC hnC
  have Y0 := wpos hβ hz z2 hT hT hmC hnC
  have main : -(m * n * (1 / 10) ^ 4 ^ (k + 1)) + Real.log (zb G β T T (m * C) (n * C)) ≤ Real.log (wb β z T T (m * C) (n * C)) := by nlinarith
  have := Real.exp_le_exp.2 main
  rwa [Real.exp_add, Real.exp_log X0, Real.exp_log Y0] at this

end YMGap.FullWidth
end
#print axioms YMGap.FullWidth.data
#print axioms YMGap.FullWidth.full_width

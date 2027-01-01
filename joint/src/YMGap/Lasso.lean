import YMGap.Turn
import YMGap.FullWidth

/-! # The box test gives the area law for Wilson loops

The torus has the sides `T`, `T` in the plane of the loop and `p`, `q` across it. The loop has the sides `a`, `b` with `T = 2 ^ (i + 1) a = 2 ^ (j + 1) b`. Its mean is bounded by the cost of the center twist, and so by the box test. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Glue YMGap.Trail YMGap.Color YMGap.Turn YMGap.Center
noncomputable section
namespace YMGap.Lasso

/-- Repeated doubling. -/
lemma chain {f : ℕ → ℝ} {h : ℕ} (step : ∀ a, 1 ≤ a → 2 * a ≤ h → f a ^ 2 ≤ |f (2 * a)|) (i : ℕ) : ∀ a, 1 ≤ a → 2 ^ i * a = h → |f a| ^ 2 ^ i ≤ |f h| := by
  induction i with
  | zero => intro a _ e; rw [pow_zero, one_mul] at e; rw [e, pow_zero, pow_one]
  | succ i ih =>
    intro a ha e
    have e' : 2 ^ i * (2 * a) = h := by rw [← e]; ring
    have le : 2 * a ≤ h := by rw [← e']; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
    have s := step a ha le
    rw [← sq_abs] at s
    calc |f a| ^ 2 ^ (i + 1) = (|f a| ^ 2) ^ 2 ^ i := by rw [← pow_mul]; congr 1; ring
      _ ≤ |f (2 * a)| ^ 2 ^ i := pow_le_pow_left₀ (sq_nonneg _) s _
      _ ≤ _ := ih (2 * a) (by omega) e'

/-- The four steps together. -/
lemma gather {V v u w D e : ℝ} {i j : ℕ} (V0 : 0 ≤ V) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (w0 : 0 ≤ w) (D0 : 0 ≤ D) (h1 : V ^ 2 ^ i ≤ v) (h2 : v ^ 2 ≤ D ^ 2 * u) (h3 : u ^ 2 ^ j ≤ w) (h4 : w ^ 2 ≤ 2 * e) :
    V ^ 2 ^ (i + j + 2) ≤ D ^ 2 ^ (j + 2) * (2 * e) := by
  have a : V ^ 2 ^ (i + 1) ≤ D ^ 2 * u := by
    calc V ^ 2 ^ (i + 1) = (V ^ 2 ^ i) ^ 2 := by rw [← pow_mul]; congr 1
      _ ≤ v ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ _ := h2
  calc V ^ 2 ^ (i + j + 2) = (V ^ 2 ^ (i + 1)) ^ 2 ^ (j + 1) := by rw [← pow_mul, ← pow_add]; congr 2; ring
    _ ≤ (D ^ 2 * u) ^ 2 ^ (j + 1) := pow_le_pow_left₀ (by positivity) a _
    _ = D ^ 2 ^ (j + 2) * (u ^ 2 ^ j) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
    _ ≤ D ^ 2 ^ (j + 2) * (2 * e) := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) h3 2).trans h4) (by positivity)

variable {d : ℕ} {G : UGroup d} {β : ℝ} {z : G.carrier}

/-- The powers of the kernel in both notations. -/
lemma pw_kpow {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (n : ℕ) : ∀ x y : SConfigG G S, pw (sHaarG G (S := S)) (fun x y => kernel β x y) n x y = kpowG G β n (x, y) := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    show ∫ u, kernel β x u * pw (sHaarG G (S := S)) (fun x y => kernel β x y) n u y ∂(sHaarG G (S := S)) = ∫ u, kernel β x u * kpowG G β n (u, y) ∂(sHaarG G (S := S))
    simp_rw [ih]

/-- The mean of the trace around the rectangle with the sides `a` and `b` at the origin, in the plane of the first two directions, divided by the dimension. -/
def wilson (G : UGroup d) (β : ℝ) (T p q : ℕ) [NeZero T] [∀ k, NeZero (sd T p q k)] (a b : ℕ) : ℝ :=
  (∫ U : GaugeConfig G (RTorus T (sd T p q)), boltz β U * reTrG G (loop U (0, 0) 0 1 a b) ∂(haarConfigG G (Site := RTorus T (sd T p q)))) / (d * partitionG G (Site := RTorus T (sd T p q)) β)

variable (hβ : 0 ≤ β) (hz : ∀ g, z * g = g * z) (neg : (z : Matrix (Fin d) (Fin d) ℂ) = -1)

include neg in
lemma z_two : z * z = 1 := Subtype.ext (by rw [Submonoid.coe_mul, neg]; simp)

/-- The partition function of the slices. -/
def zs (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) (m : ℕ) : ℝ := ∫ x, pw (sHaarG G (S := S)) (fun x y => kernel β x y) m x x ∂(sHaarG G (S := S))

section Steps
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

lemma zt_zs (m : ℕ) : Rect.zt G S β m = zs G S β m := by unfold Rect.zt Close.st zs; rw [Polar.kk_fun]

include hβ in
lemma rl2 (y : SSite S) (k : Fin 3) (b : ℕ) {m r s : ℕ} (h : m = 2 * r + 2 * s + 3) : Rect.rl (G := G) β m y k (r + 1) b ^ 2 ≤ Rect.rl (G := G) β m y k (r + 1 + r + 1) b * (d * zs G S β m) := by
  subst h; rw [← zt_zs]; exact Rect.rl_double y k b hβ r s

include hβ in
lemma sl2 {m r s : ℕ} (h : m = 2 * r + 2 * s + 3) : Polar.sl G S β m (r + 1) ^ 2 ≤ Polar.sl G S β m (r + 1 + r + 1) * ((d : ℝ) ^ 2 * zs G S β m) := by
  subst h; exact Polar.sl_double hβ r s

include hβ in
lemma zs_eq (m : ℕ) : zs G S β m = partitionG G (Site := RTorus (m + 1) S) β := by
  rw [partition_eq_trace hβ]; unfold zs; simp_rw [pw_kpow]

include hβ in
lemma cost_eq (m : ℕ) : Odd.cost (sHaarG G (S := S)) (fun x y => kernel β x y) m (center 0 z) = zs G S β m - ∫ x, kpowG G β m (x, center 0 z x) ∂(sHaarG G (S := S)) := by
  unfold Odd.cost zs; simp_rw [pw_kpow]
end Steps

/-- Division of a squared bound. -/
lemma div_step {x y c Z : ℝ} (c0 : 0 < c) (Z0 : 0 < Z) (h : x ^ 2 ≤ y * (c * Z)) : (x / (c * Z)) ^ 2 ≤ |y / (c * Z)| := by
  refine le_trans ?_ (le_abs_self _)
  have p : 0 < c * Z := mul_pos c0 Z0
  rw [div_pow, div_le_div_iff₀ (by positivity) p]
  calc x ^ 2 * (c * Z) ≤ y * (c * Z) * (c * Z) := mul_le_mul_of_nonneg_right h p.le
    _ = _ := by ring

include hβ hz neg in
/-- The bound on a torus with time `R + 1 + R + 1`. -/
theorem core (hd : 1 ≤ d) {R p q : ℕ} [∀ k, NeZero (sd (R + 1 + R + 1) p q k)] (Z0 : 0 < zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R)) {i j a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ea : 2 ^ i * a = R + 1) (eb : 2 ^ j * b = R + 1) :
    |Rect.rl (G := G) (S := sd (R + 1 + R + 1) p q) β (R + 1 + R) 0 0 a b / (d * zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R))| ^ 2 ^ (i + j + 2) ≤
      (d : ℝ) ^ 2 ^ (j + 2) * (2 * (Odd.cost (sHaarG G (S := sd (R + 1 + R + 1) p q)) (fun x y => kernel β x y) (R + 1 + R) (center 0 z) / zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R))) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have t1 := turn (G := G) (β := β) (R + 1 + R) p q b
  have t2 := Rect.rl_half (G := G) (S := sd (R + 1 + R + 1) p q) 0 0 b hβ R
  have t3 := Polar.sl_odd (G := G) (S := sd (R + 1 + R + 1) p q) hβ hz neg R
  rw [t1, zt_zs] at t2
  have s1 : ∀ a, 1 ≤ a → 2 * a ≤ R + 1 → (Rect.rl (G := G) (S := sd (R + 1 + R + 1) p q) β (R + 1 + R) 0 0 a b / (d * zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R))) ^ 2 ≤ |Rect.rl (G := G) (S := sd (R + 1 + R + 1) p q) β (R + 1 + R) 0 0 (2 * a) b / (d * zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R))| := fun a h1 h2 => by
    obtain ⟨r, rfl⟩ : ∃ r, a = r + 1 := ⟨a - 1, by omega⟩
    have := rl2 (G := G) (S := sd (R + 1 + R + 1) p q) hβ 0 0 b (m := R + 1 + R) (r := r) (s := R - r - 1) (by omega)
    rw [show r + 1 + r + 1 = 2 * (r + 1) by ring] at this
    exact div_step d0 Z0 this
  have s2 : ∀ b, 1 ≤ b → 2 * b ≤ R + 1 → (Polar.sl G (sd (R + 1 + R + 1) p q) β (R + 1 + R) b / ((d : ℝ) ^ 2 * zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R))) ^ 2 ≤ |Polar.sl G (sd (R + 1 + R + 1) p q) β (R + 1 + R) (2 * b) / ((d : ℝ) ^ 2 * zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R))| := fun b h1 h2 => by
    obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, by omega⟩
    have := sl2 (G := G) (S := sd (R + 1 + R + 1) p q) hβ (m := R + 1 + R) (r := r) (s := R - r - 1) (by omega)
    rw [show r + 1 + r + 1 = 2 * (r + 1) by ring] at this
    exact div_step (by positivity) Z0 this
  have c1 := chain s1 i a ha ea
  have c2 := chain s2 j b hb eb
  change Polar.sl G (sd (R + 1 + R + 1) p q) β (R + 1 + R) (R + 1) ^ 2 ≤ 2 * ((d : ℝ) ^ 2) ^ 2 * _ * zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R) at t3
  clear s1 s2 t1
  revert c1 c2 t2 t3 Z0
  generalize zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R) = Z
  generalize Rect.rl (G := G) (S := sd (R + 1 + R + 1) p q) β (R + 1 + R) 0 0 a b = A
  generalize Rect.rl (G := G) (S := sd (R + 1 + R + 1) p q) β (R + 1 + R) 0 0 (R + 1) b = A'
  generalize Polar.sl G (sd (R + 1 + R + 1) p q) β (R + 1 + R) b = B
  generalize Polar.sl G (sd (R + 1 + R + 1) p q) β (R + 1 + R) (R + 1) = B'
  generalize Odd.cost (sHaarG G (S := sd (R + 1 + R + 1) p q)) (fun x y => kernel β x y) (R + 1 + R) (center 0 z) = E
  intro Z0 t2 c1 c2 t3
  refine gather (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) d0.le c1 ?_ c2 ?_
  · rw [sq_abs, abs_div, abs_of_pos (by positivity : 0 < (d : ℝ) ^ 2 * Z), div_pow, div_le_iff₀ (by positivity)]
    have := le_abs_self B
    calc A' ^ 2 ≤ B * ((d : ℝ) ^ 2 * Z) := t2
      _ ≤ |B| * ((d : ℝ) ^ 2 * Z) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  · rw [sq_abs, div_pow, div_le_iff₀ (by positivity)]
    refine t3.trans_eq ?_
    field_simp

/-- The torus of the loops as a box with four sides. -/
lemma rt_zq {T p q : ℕ} [NeZero T] [∀ k, NeZero (sd T p q k)] : partitionG G (Site := RTorus T (sd T p q)) β = ZqG G β ![T, T, p, q] := partition_rtorus_eq_Zq β

include hβ hz neg in
/-- **A Wilson loop is bounded by the cost of the twist.** -/
theorem loop_twist (hd : 1 ≤ d) {T p q : ℕ} [NeZero T] [∀ k, NeZero (sd T p q k)] (hT : 2 ≤ T) (hp : 2 ≤ p) (hq : 2 ≤ q) {i j a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ea : 2 ^ (i + 1) * a = T) (eb : 2 ^ (j + 1) * b = T) :
    |wilson G β T p q a b| ^ 2 ^ (i + j + 2) ≤ (d : ℝ) ^ 2 ^ (j + 2) * (2 * (1 - Surface.twZ β z ![T, T, p, q] / ZqG G β ![T, T, p, q])) := by
  obtain ⟨R, rfl⟩ : ∃ R, T = R + 1 + R + 1 := ⟨2 ^ i * a - 1, by
    have : 1 ≤ 2 ^ i * a := Nat.mul_pos (Nat.two_pow_pos i) ha
    rw [← ea, pow_succ]; rw [show 2 ^ i * 2 * a = 2 * (2 ^ i * a) by ring]; omega⟩
  have ea' : 2 ^ i * a = R + 1 := by rw [pow_succ] at ea; have : 2 * (2 ^ i * a) = R + 1 + R + 1 := by rw [← ea]; ring
                                     omega
  have eb' : 2 ^ j * b = R + 1 := by rw [pow_succ] at eb; have : 2 * (2 ^ j * b) = R + 1 + R + 1 := by rw [← eb]; ring
                                     omega
  have zq : zs G (sd (R + 1 + R + 1) p q) β (R + 1 + R) = ZqG G β ![R + 1 + R + 1, R + 1 + R + 1, p, q] := (zs_eq hβ _).trans rt_zq
  have Z0 : 0 < ZqG G β ![R + 1 + R + 1, R + 1 + R + 1, p, q] := ((SylWilson.symSpec G hβ).spec _ p q hT hp hq).pos hT
  have h := core (G := G) hβ hz neg hd (R := R) (p := p) (q := q) (by rw [zq]; exact Z0) ha hb ea' eb'
  have tz : ∫ x, kpowG G β (R + 1 + R) (x, center 0 z x) ∂(sHaarG G (S := sd (R + 1 + R + 1) p q)) = Surface.twZ β z ![R + 1 + R + 1, R + 1 + R + 1, p, q] := by
    rw [vec_cons_eq, Surface.twZ_slices hz (z_two neg), Loop.flux_trace hz hβ]
  rw [cost_eq hβ, tz, zq, sub_div, div_self Z0.ne'] at h
  have w : wilson G β (R + 1 + R + 1) p q a b = Rect.rl (G := G) (S := sd (R + 1 + R + 1) p q) β (R + 1 + R) 0 0 a b / (d * ZqG G β ![R + 1 + R + 1, R + 1 + R + 1, p, q]) := by
    unfold wilson; rw [rt_zq]; rfl
  rw [w]; exact h

/-- From a power to the area law. -/
lemma root {V D x : ℝ} {P a b T N K : ℕ} (D1 : 1 ≤ D) (x0 : 0 ≤ x) (hP : 0 < P) (hN : 0 < N) (hT : 0 < T) (e : a * b * P = T ^ 2) (e2 : T = K * N) {r : ℕ} (hr : 2 * a * P = r * T) (h : |V| ^ P ≤ D ^ r * (x * (1 / 10) ^ K ^ 2)) :
    |V| ≤ D ^ ((2 * a : ℝ) / T) * x ^ ((a * b : ℝ) / T ^ 2) * 10 ^ (-((a * b : ℝ) / N ^ 2)) := by
  have D0 : 0 < D := by linarith
  have Nr : (0 : ℝ) < N := by exact_mod_cast hN
  have Tr : (0 : ℝ) < T := by exact_mod_cast hT
  have er : (a * b : ℝ) * P = T ^ 2 := by exact_mod_cast e
  have e2r : (T : ℝ) = K * N := by exact_mod_cast e2
  have hrr : (2 * a : ℝ) * P = r * T := by exact_mod_cast hr
  have y0 : (0 : ℝ) ≤ D ^ ((2 * a : ℝ) / T) * x ^ ((a * b : ℝ) / T ^ 2) * 10 ^ (-((a * b : ℝ) / N ^ 2)) := by positivity
  refine le_of_pow_le_pow_left₀ hP.ne' y0 (h.trans_eq ?_)
  have p0 : (D ^ ((2 * a : ℝ) / T)) ^ P = D ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul D0.le, show (2 * a : ℝ) / T * P = r by rw [div_mul_eq_mul_div, hrr, mul_div_cancel_right₀ _ Tr.ne'], Real.rpow_natCast]
  have p1 : (x ^ ((a * b : ℝ) / T ^ 2)) ^ P = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul x0, show (a * b : ℝ) / T ^ 2 * P = 1 by rw [div_mul_eq_mul_div, er, div_self (by positivity)], Real.rpow_one]
  have p2 : ((10 : ℝ) ^ (-((a * b : ℝ) / N ^ 2))) ^ P = (1 / 10) ^ K ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show -((a * b : ℝ) / N ^ 2) * P = -((K ^ 2 : ℕ) : ℝ) by
      rw [neg_mul, div_mul_eq_mul_div, er, e2r]; push_cast; field_simp, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [mul_pow, mul_pow, p0, p1, p2, mul_assoc]

include hβ hz neg in
/-- **The Lasso Theorem.** If the box test holds at one size `L`, every Wilson loop with sides `a`, `b` obeys an area law with the rate `log 10 / (2400 L) ^ 2`. The torus has the sides `T`, `T` in the plane of the loop, where `a` and `b` are `T` divided by powers of two, and any multiples of
`C` across it. -/
theorem lasso (hd : 1 ≤ d) {L : ℕ} (hL : 256 ≤ L) (h0 : Syl.A4 (SylWilson.Zw G β) L (2 * L) (2 * L) (2 * L) ≤ 0.058) {k T C m n : ℕ} (hT : T = 2 ^ (k + 1) * (2400 * L)) (hC : C = 4 ^ (k + 1) * (2400 * L)) (hm : 1 ≤ m) (hn : 1 ≤ n)
    [NeZero T] [∀ k, NeZero (sd T (m * C) (n * C) k)] {i j a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ea : 2 ^ (i + 1) * a = T) (eb : 2 ^ (j + 1) * b = T) :
    |wilson G β T (m * C) (n * C) a b| ≤ (d : ℝ) ^ ((2 * a : ℝ) / T) * (2 * (m * n)) ^ ((a * b : ℝ) / T ^ 2) * 10 ^ (-((a * b : ℝ) / (2400 * L : ℕ) ^ 2)) := by
  have N0 : 0 < 2400 * L := by omega
  have T2 : 2 ≤ T := by rw [hT]; exact (show 2 ≤ 2400 * L by omega).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have C2 : 2 ≤ C := by rw [hC]; exact (show 2 ≤ 2400 * L by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have p2 : 2 ≤ m * C := C2.trans (Nat.le_mul_of_pos_left _ hm)
  have q2 : 2 ≤ n * C := C2.trans (Nat.le_mul_of_pos_left _ hn)
  have lt := loop_twist (G := G) hβ hz neg hd T2 p2 q2 ha hb ea eb
  have fw := FullWidth.full_width hβ hz (z_two neg) hL h0 k hm hn
  rw [← hT, ← hC] at fw
  have Z0 : 0 < ZqG G β ![T, T, m * C, n * C] := ((SylWilson.symSpec G hβ).spec _ _ _ T2 p2 q2).pos T2
  have c : 1 - Surface.twZ β z ![T, T, m * C, n * C] / ZqG G β ![T, T, m * C, n * C] ≤ m * n * (1 / 10) ^ 4 ^ (k + 1) := by
    have a1 := (le_div_iff₀ Z0).2 fw
    have a2 := Real.add_one_le_exp (-((m : ℝ) * n * (1 / 10) ^ 4 ^ (k + 1)))
    linarith
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e : a * b * 2 ^ (i + j + 2) = T ^ 2 := by
    rw [sq]; nth_rewrite 1 [← ea]; rw [← eb]; ring
  refine root (P := 2 ^ (i + j + 2)) (K := 2 ^ (k + 1)) (r := 2 ^ (j + 2)) d1 (by positivity) (Nat.two_pow_pos _) N0 (by omega) e hT (by rw [← ea]; ring) (lt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [show (2 ^ (k + 1)) ^ 2 = 4 ^ (k + 1) by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  linarith

end YMGap.Lasso
end
#print axioms YMGap.Lasso.loop_twist
#print axioms YMGap.Lasso.lasso

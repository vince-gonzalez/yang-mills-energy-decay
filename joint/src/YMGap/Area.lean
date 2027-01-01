import SylSpec

/-! # From a squared cost to an area law

`Z t r` is a box with two sides `t`, `r` in a plane, and `D t r` is the cost of a twist in that plane. If twice a side squares the cost, the relative cost after `k` doublings of both sides is at
most `2 q ^ (4 ^ k)`, where `q` is read from the boxes with sides `T` and `2 T`. -/

set_option autoImplicit false
namespace YMGap.Area
open Syl

lemma grow {f : ℕ → ℝ} (h : Spec f) {t : ℕ} (ht : 2 ≤ t) {m : ℕ} (hm : 1 ≤ m) : (f (2 * t) / f t) ^ m ≤ f (m * t) := by
  have p := h.pos ht
  obtain ⟨ι, μ, j, h0, hj, hp, hs⟩ := h
  have a : f (2 * t) ≤ μ j ^ t * f t := by
    refine hasSum_le (fun i => ?_) (hs (2 * t) (by omega)) ((hs t ht).mul_left (μ j ^ t))
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hj i) t) (pow_nonneg (h0 i) t)
  have b : 0 ≤ f (2 * t) := (hs (2 * t) (by omega)).nonneg fun i => pow_nonneg (h0 i) _
  calc (f (2 * t) / f t) ^ m ≤ (μ j ^ t) ^ m := pow_le_pow_left₀ (div_nonneg b p.le) ((div_le_iff₀ p).2 a) m
    _ = μ j ^ (m * t) := by rw [← pow_mul, mul_comm]
    _ ≤ f (m * t) := le_hasSum (hs (m * t) (ht.trans (Nat.le_mul_of_pos_left t hm))) j fun i _ => pow_nonneg (h0 i) _

lemma cap {f : ℕ → ℝ} (h : Spec f) {t : ℕ} (ht : 2 ≤ t) {m : ℕ} (hm : 1 ≤ m) : f (m * t) ≤ f t ^ m := by
  have p := h.pos ht
  have q := h.pos (ht.trans (Nat.le_mul_of_pos_left t hm))
  have l := h.log_le ht (Nat.le_mul_of_pos_left t hm)
  have t0 : (t : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ t0, ← Real.log_pow] at l
  exact (Real.log_le_log_iff q (by positivity)).1 l

variable {Z D : ℕ → ℕ → ℝ}

lemma tower (pos : ∀ t r, Even t → 2 ≤ t → 2 ≤ r → 0 ≤ D t r) (sq : ∀ t r, Even t → 2 ≤ t → 2 ≤ r → D (2 * t) r ≤ D t r ^ 2 / 2)
    {T r : ℕ} (e : Even T) (h2 : 2 ≤ T) (hr : 2 ≤ r) (k : ℕ) : D (2 ^ k * T) r / 2 ≤ (D T r / 2) ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have big : 2 ≤ 2 ^ k * T := h2.trans (Nat.le_mul_of_pos_left T (Nat.two_pow_pos k))
    have s := sq (2 ^ k * T) r (e.mul_left _) big hr
    have p := pos (2 ^ k * T) r (e.mul_left _) big hr
    rw [show 2 ^ (k + 1) * T = 2 * (2 ^ k * T) by ring]
    calc D (2 * (2 ^ k * T)) r / 2 ≤ (D (2 ^ k * T) r / 2) ^ 2 := by rw [div_pow]; linarith
      _ ≤ ((D T r / 2) ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ = _ := by rw [← pow_mul, pow_succ]

/-- The number that decides: the cost of the twist at side `T`, with the loss from `T` to `2 T`. -/
noncomputable def rate (Z D : ℕ → ℕ → ℝ) (T : ℕ) : ℝ := D T T / 2 * (Z (2 * T) T * Z T T / Z (2 * T) (2 * T))

/-- **The area law from finitely many boxes.** -/
theorem area (zs : ∀ t r, Z t r = Z r t) (ds : ∀ t r, D t r = D r t) (spec : ∀ r, 2 ≤ r → Spec fun t => Z t r)
    (pos : ∀ t r, Even t → 2 ≤ t → 2 ≤ r → 0 ≤ D t r) (sq : ∀ t r, Even t → 2 ≤ t → 2 ≤ r → D (2 * t) r ≤ D t r ^ 2 / 2)
    {T : ℕ} (e : Even T) (h2 : 2 ≤ T) (k : ℕ) :
    D (2 ^ k * T) (2 ^ k * T) ≤ 2 * rate Z D T ^ (2 ^ k * 2 ^ k) * Z (2 ^ k * T) (2 ^ k * T) := by
  have m1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set M := 2 ^ k with hM
  have big : 2 ≤ M * T := h2.trans (Nat.le_mul_of_pos_left T m1)
  have up : D (M * T) (M * T) / 2 ≤ (D T T / 2) ^ (M * M) := by
    have a := tower pos sq e h2 big k
    have b := tower pos sq e h2 h2 k
    rw [← hM] at a b
    rw [ds T (M * T)] at a
    have p := pos (M * T) T (e.mul_left _) big h2
    calc _ ≤ _ := a
      _ ≤ ((D T T / 2) ^ M) ^ M := pow_le_pow_left₀ (by positivity) b M
      _ = _ := by rw [← pow_mul]
  have zp : ∀ t r, 2 ≤ t → 2 ≤ r → 0 < Z t r := fun t r ht hr => (spec r hr).pos ht
  have p1 := zp (2 * T) (2 * T) (by omega) (by omega)
  have p2 := zp (2 * T) T (by omega) h2
  have p3 := zp T T h2 h2
  have lo : (Z (2 * T) (2 * T) / (Z (2 * T) T * Z T T)) ^ (M * M) ≤ Z (M * T) (M * T) := by
    have a : (Z (2 * T) (M * T) / Z T (M * T)) ^ M ≤ Z (M * T) (M * T) := grow (spec (M * T) big) h2 m1
    have b : (Z (2 * T) (2 * T) / Z T (2 * T)) ^ M ≤ Z (M * T) (2 * T) := grow (spec (2 * T) (by omega)) h2 m1
    have c : Z (M * T) T ≤ Z T T ^ M := cap (spec T h2) h2 m1
    rw [zs T (2 * T), zs (M * T)] at b
    rw [zs (M * T) T] at c
    have p4 := zp T (M * T) h2 big
    calc _ = ((Z (2 * T) (2 * T) / Z (2 * T) T) ^ M / Z T T ^ M) ^ M := by rw [← div_pow, ← pow_mul, div_div]
      _ ≤ (Z (2 * T) (M * T) / Z T (M * T)) ^ M := by
        refine pow_le_pow_left₀ (by positivity) ?_ M
        exact div_le_div₀ ((by positivity : (0 : ℝ) ≤ _).trans b) b p4 c
      _ ≤ _ := a
  have r0 : 0 ≤ rate Z D T := by unfold rate; have := pos T T e h2 h2; positivity
  have key : rate Z D T ^ (M * M) * (Z (2 * T) (2 * T) / (Z (2 * T) T * Z T T)) ^ (M * M) = (D T T / 2) ^ (M * M) := by
    rw [← mul_pow]; congr 1; unfold rate; field_simp
  have := mul_le_mul_of_nonneg_left lo (pow_nonneg r0 (M * M))
  rw [key] at this
  linarith

end YMGap.Area
#print axioms YMGap.Area.area

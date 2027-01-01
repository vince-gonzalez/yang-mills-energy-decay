import Mathlib

/-! # The recursion over scales with a growing cross-section

`z a b i j` is the logarithm of a box whose sides are `2 ^ a`, `2 ^ b`, `2 ^ i`, `2 ^ j` units, `w` the same with a twist in the plane of the first two. The sides of the plane are doubled once while the sides
across it are doubled twice. The cost `z - w` of the twist is then raised to the fourth power and multiplied by a constant, which gives an area law for all cross-sections. -/

set_option autoImplicit false
namespace YMGap.Thick

/-- What is used of the two families of boxes. -/
structure Data (z w : ℕ → ℕ → ℕ → ℕ → ℝ) (η : ℝ) : Prop where
  z01 : ∀ a b i j, z a b i j = z b a i j
  z12 : ∀ a b i j, z a b i j = z a i b j
  z23 : ∀ a b i j, z a b i j = z a b j i
  w01 : ∀ a b i j, w a b i j = w b a i j
  w23 : ∀ a b i j, w a b i j = w a b j i
  cost : ∀ a b i j, w a b i j ≤ z a b i j
  pz : ∀ a b i j, z (a + 1) b i j ≤ 2 * z a b i j
  pw : ∀ a b i j, w a b (i + 1) j ≤ 2 * w a b i j
  box : ∀ i b c d, b ≤ i + 1 → c ≤ i + 1 → d ≤ i + 1 → 2 * z i b c d - z (i + 1) b c d ≤ η ^ 2 ^ i
  tail : ∀ a b i j, 2 * w a b i j - w a b (i + 1) j ≤ 1 → 2 * w a b (i + 1) j - w a b (i + 2) j ≤ 8 * (2 * w a b i j - w a b (i + 1) j) ^ 2
  plane : ∀ a b i j, 2 * z a b i j - z (a + 1) b i j ≤ 1 / 2 → z a b i j - w a b i j ≤ 1 / 4 →
    z (a + 1) b i j - w (a + 1) b i j ≤ 2 * (z a b i j - w a b i j) ^ 2
  free : ∀ a b i j, 2 * z a b i j - z (a + 1) b i j ≤ 1 / 8 → z a b i j - w a b i j ≤ 4 * (2 * z a b i j - z (a + 1) b i j)

variable {z w : ℕ → ℕ → ℕ → ℕ → ℝ} {η : ℝ}

namespace Data
variable (h : Data z w η)
include h

lemma toFirst (a b i j : ℕ) : z a b i j = z i a b j := by rw [h.z12, h.z01]

lemma boxC (i a b j : ℕ) (ha : a ≤ i + 1) (hb : b ≤ i + 1) (hj : j ≤ i + 1) : 2 * z a b i j - z a b (i + 1) j ≤ η ^ 2 ^ i := by
  rw [h.toFirst a b i j, h.toFirst a b (i + 1) j]; exact h.box i a b j ha hb hj

lemma boxD (j a b i : ℕ) (ha : a ≤ j + 1) (hb : b ≤ j + 1) (hi : i ≤ j + 1) : 2 * z a b i j - z a b i (j + 1) ≤ η ^ 2 ^ j := by
  rw [h.z23 a b i j, h.z23 a b i (j + 1)]; exact h.boxC j a b i ha hb hi

lemma pzC (a b i j : ℕ) : z a b (i + 1) j ≤ 2 * z a b i j := by
  rw [h.toFirst a b i j, h.toFirst a b (i + 1) j]; exact h.pz i a b j

lemma pzD (a b i j : ℕ) : z a b i (j + 1) ≤ 2 * z a b i j := by
  rw [h.z23 a b i j, h.z23 a b i (j + 1)]; exact h.pzC a b j i

/-- The number in the plane for wide cross-sections. -/
lemma wide (e0 : 0 < η) (e1 : η ≤ 1) (a b m : ℕ) (hb : b ≤ a + 1) :
    2 * z a b (a + 1 + m) (a + 1 + m) - z (a + 1) b (a + 1 + m) (a + 1 + m) ≤ 8 ^ m * η ^ 2 ^ a := by
  induction m with
  | zero => simpa using h.box a b (a + 1) (a + 1) hb le_rfl le_rfl
  | succ m ih =>
    set i := a + 1 + m with hi
    have le : η ^ 2 ^ i ≤ η ^ 2 ^ a := pow_le_pow_of_le_one e0.le e1 (Nat.pow_le_pow_right two_pos (by omega))
    have c := h.boxC i (a + 1) b i (by omega) (by omega) (by omega)
    have d := h.boxD i (a + 1) b (i + 1) (by omega) (by omega) le_rfl
    have p := h.pzC a b i i
    have q := h.pzD a b (i + 1) i
    have big : η ^ 2 ^ a ≤ 8 ^ m * η ^ 2 ^ a := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have pos : 0 < (8 : ℝ) ^ m * η ^ 2 ^ a := by positivity
    rw [show a + 1 + (m + 1) = i + 1 by omega, show (8 : ℝ) ^ (m + 1) * η ^ 2 ^ a = 8 * (8 ^ m * η ^ 2 ^ a) by rw [pow_succ]; ring]
    linarith

/-- One doubling across the plane. -/
lemma across (a b i j : ℕ) {Q : ℝ} (hQ : 2 * z a b i j - z a b (i + 1) j ≤ Q) (s : Q + (z a b (i + 1) j - w a b (i + 1) j) ≤ 1) :
    z a b (i + 2) j - w a b (i + 2) j ≤ 2 * (z a b (i + 1) j - w a b (i + 1) j) + 8 * (Q + (z a b (i + 1) j - w a b (i + 1) j)) ^ 2 := by
  have c := h.cost a b i j
  have t0 : 0 ≤ 2 * w a b i j - w a b (i + 1) j := by linarith [h.pw a b i j]
  have t1 : 2 * w a b i j - w a b (i + 1) j ≤ Q + (z a b (i + 1) j - w a b (i + 1) j) := by linarith
  have t := h.tail a b i j (t1.trans s)
  have m := pow_le_pow_left₀ t0 t1 2
  have p := h.pzC a b (i + 1) j
  linarith

/-- Both sides across the plane once. -/
lemma level (e0 : 0 < η) (e1 : η ≤ 1 / 100) (a b i : ℕ) (ha : a ≤ i + 1) (hb : b ≤ i + 1) (s : z a b (i + 1) (i + 1) - w a b (i + 1) (i + 1) ≤ 1 / 100) :
    z a b (i + 2) (i + 2) - w a b (i + 2) (i + 2) ≤ 9 * (z a b (i + 1) (i + 1) - w a b (i + 1) (i + 1)) + 576 * η ^ 2 ^ (i + 1) := by
  set e := η ^ 2 ^ i with he
  have ee : η ^ 2 ^ (i + 1) = e ^ 2 := by rw [he, ← pow_mul, pow_succ]
  have ep : 0 < e := by positivity
  have es : e ≤ 1 / 100 := (pow_le_of_le_one e0.le (by linarith) (by positivity)).trans e1
  have f0 := h.cost a b (i + 1) (i + 1)
  have f1 := h.cost a b (i + 2) (i + 1)
  have q1 := h.boxC i a b (i + 1) ha hb le_rfl
  have r1 := h.across a b i (i + 1) q1 (by linarith)
  have small : e ^ 2 ≤ 1 / 100 * e := by nlinarith
  have q2 : 2 * z a b i (i + 2) - z a b (i + 1) (i + 2) ≤ 3 * e := by
    have x1 := h.boxC i a b (i + 1) ha hb le_rfl
    have x2 := h.boxD (i + 1) a b (i + 1) (by omega) (by omega) (by omega)
    have x3 := h.pzD a b i (i + 1)
    rw [ee] at x2
    change 2 * z a b (i + 1) (i + 1) - z a b (i + 1) (i + 2) ≤ e ^ 2 at x2
    change z a b i (i + 2) ≤ 2 * z a b i (i + 1) at x3
    linarith
  set F := z a b (i + 1) (i + 1) - w a b (i + 1) (i + 1) with hF
  set F1 := z a b (i + 2) (i + 1) - w a b (i + 2) (i + 1) with hF1
  have hFp : 0 ≤ F := by linarith
  have hF1p : 0 ≤ F1 := by linarith
  have b1 : F1 ≤ 3 * F + 16 * e ^ 2 := by nlinarith [sq_nonneg (e - F)]
  have b1' : F1 ≤ 1 / 30 := by nlinarith
  have sw : z a b (i + 1) (i + 2) - w a b (i + 1) (i + 2) = F1 := by rw [h.z23 a b (i + 1) (i + 2), h.w23 a b (i + 1) (i + 2)]
  have r2 := h.across a b i (i + 2) q2 (by rw [sw]; linarith)
  rw [sw] at r2
  rw [ee]
  nlinarith [sq_nonneg (3 * e - F1)]

/-- **The recursion.** -/
theorem core (e0 : 0 < η) (e1 : η ≤ 1 / 10 ^ 10) (k : ℕ) :
    z (k + 1) (k + 1) (2 * k + 2) (2 * k + 2) - w (k + 1) (k + 1) (2 * k + 2) (2 * k + 2) ≤ 1 / 10 * (1 / 10) ^ 4 ^ (k + 1) := by
  have e2 : η ≤ 1 / 100 := e1.trans (by norm_num)
  induction k with
  | zero =>
    have b := h.box 1 1 2 2 (by norm_num) le_rfl le_rfl
    have s : η ^ 2 ^ 1 ≤ (1 / 10 ^ 10) ^ 2 := by simpa using pow_le_pow_left₀ e0.le e1 2
    have f := h.free 1 1 2 2 (b.trans (s.trans (by norm_num)))
    norm_num at s f b ⊢
    linarith
  | succ k ih =>
    set K := k + 1 with hK
    set E := η ^ 2 ^ (2 * K) with hE
    set q := (1 / 10 : ℝ) ^ 4 ^ K with hq
    have q0 : 0 < q := by positivity
    have q1 : q ≤ 1 / 10 := pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
    have q4 : (1 / 10 : ℝ) ^ 4 ^ (K + 1) = q ^ 4 := by rw [hq, ← pow_mul, pow_succ]
    have Ep : 0 < E := by positivity
    have Eq' : E ≤ 1 / 10 ^ 6 * q ^ 4 := by
      have a : E = η ^ 4 ^ K := by rw [hE, pow_mul]; norm_num
      have b : η ^ 4 ^ K ≤ (1 / 10 ^ 10) ^ 4 ^ K := pow_le_pow_left₀ e0.le e1 _
      have c : ((1 : ℝ) / 10 ^ 10) ^ 4 ^ K = (1 / 10 ^ 6) ^ 4 ^ K * q ^ 4 := by
        rw [hq, ← pow_mul, mul_comm (4 ^ K) 4, pow_mul, ← mul_pow]; norm_num
      have d : ((1 : ℝ) / 10 ^ 6) ^ 4 ^ K ≤ 1 / 10 ^ 6 := pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
      rw [a]; refine b.trans ?_; rw [c]
      exact mul_le_mul_of_nonneg_right d (by positivity)
    -- twice each side of the plane
    have num : (8 : ℝ) ^ k * η ^ 2 ^ K ≤ 1 / 2 := by
      have a : (8 : ℝ) ^ k ≤ 8 ^ 2 ^ K := pow_le_pow_right₀ (by norm_num) (by have := Nat.lt_two_pow_self (n := K); omega)
      calc _ ≤ (8 : ℝ) ^ 2 ^ K * η ^ 2 ^ K := mul_le_mul_of_nonneg_right a (by positivity)
        _ = (8 * η) ^ 2 ^ K := (mul_pow _ _ _).symm
        _ ≤ 8 * η := pow_le_of_le_one (by positivity) (by linarith) (by positivity)
        _ ≤ 1 / 2 := by linarith
    have idx : 2 * k + 2 = K + 1 + k := by omega
    have n1 := h.wide e0 (by linarith) K K k (by omega)
    have n2 := h.wide e0 (by linarith) K (K + 1) k le_rfl
    rw [← idx] at n1 n2
    have c0 := h.cost K K (2 * k + 2) (2 * k + 2)
    have c1 := h.cost (K + 1) K (2 * k + 2) (2 * k + 2)
    have c2 := h.cost (K + 1) (K + 1) (2 * k + 2) (2 * k + 2)
    have p1 := h.plane K K (2 * k + 2) (2 * k + 2) (n1.trans num) (by linarith)
    set F := z K K (2 * k + 2) (2 * k + 2) - w K K (2 * k + 2) (2 * k + 2) with hF
    set F1 := z (K + 1) K (2 * k + 2) (2 * k + 2) - w (K + 1) K (2 * k + 2) (2 * k + 2) with hF1
    have F0 : 0 ≤ F := by linarith
    have F10 : 0 ≤ F1 := by linarith
    have sq1 : F ^ 2 ≤ (1 / 10 * q) ^ 2 := pow_le_pow_left₀ F0 ih 2
    have b1 : F1 ≤ 1 / 50 * q ^ 2 := by nlinarith
    have q2 : q ^ 2 ≤ 1 / 100 := by nlinarith
    have sw : z K (K + 1) (2 * k + 2) (2 * k + 2) - w K (K + 1) (2 * k + 2) (2 * k + 2) = F1 := by rw [h.z01 K, h.w01 K]
    have p2 := h.plane K (K + 1) (2 * k + 2) (2 * k + 2) (n2.trans num) (by rw [sw]; linarith)
    rw [sw] at p2
    set F2 := z (K + 1) (K + 1) (2 * k + 2) (2 * k + 2) - w (K + 1) (K + 1) (2 * k + 2) (2 * k + 2) with hF2
    have b2 : F2 ≤ 1 / 1250 * q ^ 4 := by
      have := pow_le_pow_left₀ F10 b1 2
      calc F2 ≤ 2 * F1 ^ 2 := p2
        _ ≤ 2 * (1 / 50 * q ^ 2) ^ 2 := by linarith
        _ = _ := by ring
    have q3 : q ^ 4 ≤ 1 / 10000 := by nlinarith [sq_nonneg q]
    -- twice each side across, two times
    have l1 := h.level e0 e2 (K + 1) (K + 1) (2 * k + 1) (by omega) (by omega) (by change F2 ≤ _; linarith)
    change z (K + 1) (K + 1) (2 * k + 3) (2 * k + 3) - w (K + 1) (K + 1) (2 * k + 3) (2 * k + 3) ≤ 9 * F2 + 576 * η ^ 2 ^ (2 * k + 1 + 1) at l1
    rw [show 2 * k + 1 + 1 = 2 * K by omega] at l1
    have l2 := h.level e0 e2 (K + 1) (K + 1) (2 * k + 2) (by omega) (by omega) (by change z (K + 1) (K + 1) (2 * k + 3) (2 * k + 3) - w (K + 1) (K + 1) (2 * k + 3) (2 * k + 3) ≤ _; linarith)
    change z (K + 1) (K + 1) (2 * k + 4) (2 * k + 4) - w (K + 1) (K + 1) (2 * k + 4) (2 * k + 4) ≤
      9 * (z (K + 1) (K + 1) (2 * k + 3) (2 * k + 3) - w (K + 1) (K + 1) (2 * k + 3) (2 * k + 3)) + 576 * η ^ 2 ^ (2 * k + 2 + 1) at l2
    have le : η ^ 2 ^ (2 * k + 2 + 1) ≤ E := pow_le_pow_of_le_one e0.le (by linarith) (Nat.pow_le_pow_right two_pos (by omega))
    rw [show 2 * K + 2 = 2 * k + 4 by omega, q4]
    have : 0 < q ^ 4 := by positivity
    linarith

/-- The box which decides all wider ones. -/
theorem last (e0 : 0 < η) (e1 : η ≤ 1 / 10 ^ 10) (k : ℕ) :
    (2 * z (k + 1) (k + 1) (2 * k + 2) (2 * k + 2) - z (k + 1) (k + 1) (2 * k + 3) (2 * k + 2)) +
      (2 * z (k + 1) (k + 1) (2 * k + 3) (2 * k + 2) - z (k + 1) (k + 1) (2 * k + 3) (2 * k + 3)) +
      (z (k + 1) (k + 1) (2 * k + 3) (2 * k + 3) - w (k + 1) (k + 1) (2 * k + 3) (2 * k + 3)) ≤ (1 / 10) ^ 4 ^ (k + 1) := by
  have c := h.core e0 e1 k
  set q := (1 / 10 : ℝ) ^ 4 ^ (k + 1) with hq
  have q0 : 0 < q := by positivity
  have q1 : q ≤ 1 / 10 := pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
  have l := h.level e0 (e1.trans (by norm_num)) (k + 1) (k + 1) (2 * k + 1) (by omega) (by omega) (c.trans (by linarith))
  have a := h.boxC (2 * k + 2) (k + 1) (k + 1) (2 * k + 2) (by omega) (by omega) (by omega)
  have b := h.boxD (2 * k + 2) (k + 1) (k + 1) (2 * k + 3) (by omega) (by omega) le_rfl
  have E : η ^ 2 ^ (2 * k + 2) ≤ 1 / 10 ^ 9 * q := by
    have a : (2 : ℕ) ^ (2 * k + 2) = 4 ^ (k + 1) := by rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; norm_num
    have c : ((1 : ℝ) / 10 ^ 10) ^ 4 ^ (k + 1) = (1 / 10 ^ 9) ^ 4 ^ (k + 1) * q := by rw [hq, ← mul_pow]; norm_num
    rw [a]
    refine (pow_le_pow_left₀ e0.le e1 _).trans ?_
    rw [c]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)) q0.le
  change z (k + 1) (k + 1) (2 * k + 3) (2 * k + 3) - w (k + 1) (k + 1) (2 * k + 3) (2 * k + 3) ≤
    9 * (z (k + 1) (k + 1) (2 * k + 2) (2 * k + 2) - w (k + 1) (k + 1) (2 * k + 2) (2 * k + 2)) + 576 * η ^ 2 ^ (2 * k + 2) at l
  change 2 * z (k + 1) (k + 1) (2 * k + 2) (2 * k + 2) - z (k + 1) (k + 1) (2 * k + 3) (2 * k + 2) ≤ _ at a
  change 2 * z (k + 1) (k + 1) (2 * k + 3) (2 * k + 2) - z (k + 1) (k + 1) (2 * k + 3) (2 * k + 3) ≤ _ at b
  linarith

end Data
end YMGap.Thick
#print axioms YMGap.Thick.Data.last

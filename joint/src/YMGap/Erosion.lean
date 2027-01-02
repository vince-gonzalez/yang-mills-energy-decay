import YMGap.Thin
import YMGap.Tile
import YMGap.Climb

/-! # Erosion

The box test number depends on `β` and on the length of the box. Suppose its derivative in `β` is at most `r(β)` times its loss per unit of relative length. Then a growth of `β` acts like a loss of length: each unit of length is worn away at the rate `r`. So a box that is longer by the factor `exp (∫ r)`, and a
logarithm, still passes. The hypothesis is open. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.FullWidth Syl
noncomputable section
namespace YMGap.Erosion

variable {d : ℕ}

/-- The number of the box with length `t` and three sides `V`. -/
def cell (G : UGroup d) (V t : ℕ) (β : ℝ) : ℝ := A4 (SylWilson.Zw G β) t V V V

/-- **The length inequality** on `[b₀, b₁]` with the rate `r`. It is asked only where the number of the box with length `S` and sides `2 S` is at most `ε`. It is open. -/
def LengthBound (G : UGroup d) (b₀ b₁ ε : ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ x, b₀ ≤ x → x ≤ b₁ → ∀ t S : ℕ, 256 ≤ t → t < S → cell G (2 * S) S x ≤ ε →
    deriv (cell G (2 * S) (t + 1)) x ≤ r x * ((t + 1 : ℕ) * (cell G (2 * S) t x - cell G (2 * S) (t + 1) x))

variable {G : UGroup d}

lemma cell_diff {β : ℝ} (hβ : 0 ≤ β) {V t : ℕ} (hV : 2 ≤ V) (ht : 2 ≤ t) : DifferentiableAt ℝ (cell G V t) β := by
  haveI : ∀ μ, NeZero ((![t, V, V, V] : Fin 4 → ℕ) μ) := fun μ => ⟨by fin_cases μ <;> simp <;> omega⟩
  haveI : ∀ μ, NeZero ((![2 * t, V, V, V] : Fin 4 → ℕ) μ) := fun μ => ⟨by fin_cases μ <;> simp <;> omega⟩
  have sp := (SylWilson.symSpec G hβ).spec V V V hV hV hV
  have a := Climb.log_deriv (G := G) β ![t, V, V, V] (sp.pos ht)
  have b := Climb.log_deriv (G := G) β ![2 * t, V, V, V] (sp.pos (by omega))
  exact ((a.const_mul 2).sub b).differentiableAt

/-- The crude bound of the number by the volume. -/
lemma crude {β : ℝ} (hβ : 0 ≤ β) {V t : ℕ} (hV : 1 ≤ V) (ht : 1 ≤ t) : cell G V t β ≤ 24 * β * t * (V : ℝ) ^ 3 := by
  haveI : ∀ μ, NeZero ((![t, V, V, V] : Fin 4 → ℕ) μ) := fun μ => ⟨by fin_cases μ <;> simp <;> omega⟩
  haveI : ∀ μ, NeZero ((![2 * t, V, V, V] : Fin 4 → ℕ) μ) := fun μ => ⟨by fin_cases μ <;> simp <;> omega⟩
  have a := partition_bounds (G := G) (Site := QTorus ![t, V, V, V]) hβ
  have b := partition_bounds (G := G) (Site := QTorus ![2 * t, V, V, V]) hβ
  have c : Fintype.card (QTorus ![2 * t, V, V, V]) = 2 * t * V ^ 3 := by
    rw [Fintype.card_pi, Fin.prod_univ_four]
    simp only [ZMod.card]
    simp; ring
  rw [card_plaquette, c, ← Zq_eq] at b
  rw [← Zq_eq] at a
  have l1 : Real.log (ZqG G β ![t, V, V, V]) ≤ 0 := Real.log_nonpos ((Real.exp_pos _).le.trans a.1) a.2
  have l2 := Real.log_le_log (Real.exp_pos _) b.1
  rw [Real.log_exp] at l2
  push_cast at l2
  show 2 * Real.log (ZqG G β ![t, V, V, V]) - Real.log (ZqG G β ![2 * t, V, V, V]) ≤ _
  linarith only [l1, l2]

lemma quartic {x : ℝ} (x0 : 0 ≤ x) : x ^ 4 ≤ 384 * Real.exp (x / 2) := by
  have h := Real.pow_div_factorial_le_exp (x / 2) (by linarith) 4
  norm_num [Nat.factorial] at h
  linarith only [h]

/-- The part of the bound that comes from the crude estimate. -/
lemma rest {b E T m S : ℝ} (b0 : 0 ≤ b) (T0 : 0 ≤ T) (m0 : 0 ≤ m) (E0 : 0 ≤ E) (hE : 8 ≤ E * m) (hS : 2 * S = m * T) {n τ : ℕ} (hn : (n : ℝ) = S) (hτ : (τ : ℝ) = T) (E1 : E ≤ 1) :
    24 * b * T * (m * T) ^ 3 * 2 ^ τ * (1 - E / 2) ^ n ≤ 9216 * b * m ^ 3 * Real.exp (-(T / 2)) := by
  have p1 : (1 - E / 2) ^ n ≤ Real.exp (-(E / 2 * S)) := by
    have := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(E / 2))] : 1 - E / 2 ≤ Real.exp (-(E / 2))) n
    rw [← Real.exp_nat_mul, hn] at this
    exact this.trans_eq (by congr 1; ring)
  have p2 : (2 : ℝ) ^ τ ≤ Real.exp T := by
    have := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) τ
    rw [← Real.exp_nat_mul, hτ, mul_one] at this
    exact this
  have p3 : Real.exp T * Real.exp (-(E / 2 * S)) ≤ Real.exp (-T) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right hE T0
    have e : E / 2 * S = E * m * T / 4 := by linear_combination E / 4 * hS
    rw [e]; linarith only [this]
  have p4 : (2 : ℝ) ^ τ * (1 - E / 2) ^ n ≤ Real.exp (-T) :=
    (mul_le_mul p2 p1 (pow_nonneg (by linarith) _) (Real.exp_pos _).le).trans p3
  have q := quartic T0
  have p5 : T ^ 4 * Real.exp (-T) ≤ 384 * Real.exp (-(T / 2)) := by
    have := mul_le_mul_of_nonneg_right q (Real.exp_pos (-T)).le
    refine this.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have c0 : 0 ≤ 24 * b * m ^ 3 := by positivity
  calc 24 * b * T * (m * T) ^ 3 * 2 ^ τ * (1 - E / 2) ^ n = 24 * b * m ^ 3 * (T ^ 4 * (2 ^ τ * (1 - E / 2) ^ n)) := by ring
    _ ≤ 24 * b * m ^ 3 * (T ^ 4 * Real.exp (-T)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p4 (by positivity)) c0
    _ ≤ 24 * b * m ^ 3 * (384 * Real.exp (-(T / 2))) := mul_le_mul_of_nonneg_left p5 c0
    _ = _ := by ring

/-- As long as the number stays below `ε`, it stays below `ε / 2`. -/
lemma early {b₀ b₁ : ℝ} {R r : ℝ → ℝ} (h0 : 0 ≤ b₀) (hb : b₀ ≤ b₁) (dR : ∀ x, b₀ ≤ x → x ≤ b₁ → HasDerivAt R (r x) x) (r0 : ∀ x, b₀ ≤ x → x ≤ b₁ → 0 ≤ r x)
    {L₀ : ℕ} (hL : 256 ≤ L₀) {ε : ℝ} (pass : Climb.num G b₀ L₀ ≤ 0.058) (bound : LengthBound G b₀ b₁ ε r) {m k : ℕ} (so : ∀ x, b₀ ≤ x → x ≤ b₁ → cell G (2 * (m * (L₀ * k))) (m * (L₀ * k)) x ≤ ε) (hk : 1 ≤ k) (hm : 8 * Real.exp (R b₁ - R b₀) ≤ m)
    (hs : (16 + 9216 * b₁) * (m : ℝ) ^ 3 * Real.exp (-((k : ℝ) / 50)) ≤ ε / 2) : cell G (2 * (m * (L₀ * k))) (m * (L₀ * k)) b₁ ≤ ε / 2 := by
  have g0 := Scale.grows dR r0 le_rfl hb
  have m8 : (8 : ℝ) ≤ m := by
    have := Real.one_le_exp (sub_nonneg.2 g0); linarith
  have m2 : 8 ≤ m := by exact_mod_cast m8
  set T := 2 * (L₀ * k) with hT
  have lk : L₀ ≤ L₀ * k := Nat.le_mul_of_pos_right _ hk
  set S := m * (L₀ * k) with hS
  have eS : 2 * S = m * T := by rw [hS, hT]; ring
  have TS : T ≤ S := by rw [hS, hT]; exact Nat.mul_le_mul_right _ (by omega)
  have b1 : 0 ≤ b₁ := h0.trans hb
  have l0 : (0 : ℝ) < L₀ := by exact_mod_cast (show 0 < L₀ by omega)
  have V2 : 2 ≤ 2 * S := by omega
  have key := Thin.thin (u := fun t x => cell G (2 * S) t x) (J := fun t x => deriv (cell G (2 * S) t) x) (R := R) (r := r) (τ := T) (L := S)
    (a := 8 * (m : ℝ) ^ 3 * (2 * Real.exp (-((T : ℝ) / (100 * L₀))))) (U := 24 * b₁ * T * (m * T : ℝ) ^ 3) hb TS (by positivity) (by positivity) dR r0
    (fun t ht _ x hx _ => (cell_diff (h0.trans hx) V2 (by omega)).hasDerivAt)
    (fun t ht hl x hx hx' => bound x hx hx' t S (by omega) hl (so x hx hx'))
    (fun t ht _ => by
      show A4 (SylWilson.Zw G b₀) (t + 1) (2 * S) (2 * S) (2 * S) ≤ _
      rw [eS]
      exact Tile.long (SylWilson.symSpec G h0) hL pass (by omega) (by omega) (by omega))
    (fun x hx hx' => by
      refine (crude (h0.trans hx) (by omega) (by omega)).trans ?_
      have e : ((2 * S : ℕ) : ℝ) = m * T := by rw [eS]; push_cast; ring
      rw [e]
      have : 0 ≤ (T : ℝ) * (m * T : ℝ) ^ 3 := by positivity
      nlinarith only [this, hx'])
  have E0 := Real.exp_pos (-(R b₁ - R b₀))
  have EE : Real.exp (-(R b₁ - R b₀)) * Real.exp (R b₁ - R b₀) = 1 := by rw [← Real.exp_add]; simp
  have q := rest (b := b₁) (E := Real.exp (-(R b₁ - R b₀))) (T := T) (m := m) (S := S) b1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) E0.le
    (by have := mul_le_mul_of_nonneg_left hm E0.le; linarith only [this, EE]) (by exact_mod_cast eS) (n := S) (τ := T) rfl rfl (Real.exp_le_one_iff.2 (by linarith))
  have e1 : (T : ℝ) / (100 * L₀) = k / 50 := by rw [hT]; push_cast; field_simp; norm_num
  have e2 : Real.exp (-((T : ℝ) / 2)) ≤ Real.exp (-((k : ℝ) / 50)) := by
    apply Real.exp_le_exp.2
    have l1 : (1 : ℝ) ≤ L₀ := by exact_mod_cast (show 1 ≤ L₀ by omega)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [hT]; push_cast
    nlinarith only [l1, k0]
  have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 9216 * b₁ * (m : ℝ) ^ 3)
  rw [e1] at key
  have key' : cell G (2 * S) S b₁ ≤ ε / 2 := by linarith only [key, q, e3, hs]
  exact key'

end YMGap.Erosion
end
#print axioms YMGap.Erosion.early

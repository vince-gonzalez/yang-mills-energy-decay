import YMGap.Lines
import YMGap.Odd
import YMGap.Center

/-! # Two lines around the box in a slice

The lines go around the box in the first direction of the slice, one at time zero and one later. The product along such a line changes its sign under the center symmetry. -/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Paths YMGap.Glue YMGap.Trail YMGap.Color YMGap.Close YMGap.Center
noncomputable section
namespace YMGap.Polar

attribute [local irreducible] pw tot st hol haarConfigG sHaarG tHaarG

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

/-- The integral with the traces along two lines around the box in the slice, `b` steps of time apart. -/
def sl (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) (m b : ℕ) : ℝ := ∫ U : GaugeConfig G (RTorus (m + 1) S),
  boltz β U * pair (run U ((0, 0) : RTorus (m + 1) S) 1 (S 0)) (run U (walk ((0, 0) : RTorus (m + 1) S) 0 b) 1 (S 0)) ∂(haarConfigG G (Site := RTorus (m + 1) S))

/-- The observable. -/
def ob (x z : SConfigG G S) : ℝ := pair (srun x 0 0 (S 0)) (srun z 0 0 (S 0))

lemma ob_cont : Continuous fun p : SConfigG G S × SConfigG G S => ob p.1 p.2 :=
  pair_cont.comp (((Rect.srun_cont 0 _ 0).comp continuous_fst).prodMk ((Rect.srun_cont 0 _ 0).comp continuous_snd))

variable (hβ : 0 ≤ β)

lemma kk_fun : kk (tHaarG G (S := S)) (sk β) = fun x y => kernel β x y := funext fun x => funext fun y => sk_kk x y

include hβ in
lemma ker : Ker fun x y : SConfigG G S => kernel β x y := by rw [← kk_fun]; exact kk_ker (sk_stp hβ)

include hβ in
lemma sl_duo {m n R : ℕ} (h : m = n + 1 + R) : sl G S β m (R + 1) = duo (sHaarG G (S := S)) (fun x y => kernel β x y) ob R n := by
  subst h
  have hs := sk_stp (G := G) (S := S) hβ
  have mO : Measurable (Function.uncurry (ob (G := G) (S := S))) := ob_cont.measurable
  have e : sl G S β (n + 1 + R) (R + 1) = ∫ U, clo (sk β) Rect.oo (n + 1 + R) (R + 1) (fun x z _ => ob x z) (path U) ∂(haarConfigG G (Site := RTorus (n + 1 + R + 1) S)) := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show boltz β U * _ = wt (sk β) (n + 1 + R) (path U) (path U 0).1 * _
    have w1 : walk ((0, 0) : RTorus (n + 1 + R + 1) S) 0 (R + 1) = (((R + 1 : ℕ) : ZMod (n + 1 + R + 1)), 0) := by
      have := walk_time (m := n + 1 + R) (0 : SSite S) (R + 1) 0
      rw [zero_add] at this; rw [← this]; congr 1
    rw [boltz_wt, w1, at_path _ U (by omega)]
    have r := fun t => run_space (m := n + 1 + R) U t 0 (S 0) (0 : SSite S)
    exact congrArg₂ (fun a b => _ * pair a b) (r 0) (r _)
  rw [e, path_int (clo_m hs Rect.oo _ _ (mO.comp measurable_fst)), clo_duo hs Rect.oo n R mO fun x z => pair_le _ _, kk_fun]

/-- The real and imaginary part of the trace along the line. -/
def ff (c : Bool) (x : SConfigG G S) : ℝ := co c (ctr (srun x 0 0 (S 0)))

lemma ctr_le (u : G.carrier) : ‖ctr u‖ ≤ d := by
  unfold ctr Matrix.trace
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => en_le u i i).trans_eq (by simp))

include hβ in
lemma sl_glued {m n R : ℕ} (h : m = n + 1 + R) : sl G S β m (R + 1) = glued (sHaarG G (S := S)) (fun x y => kernel β x y) (fun x y => kernel β x y) ff R n := by
  rw [sl_duo hβ h]
  exact duo_glued (ker hβ) R n (fun c => ((co_cont c).comp (ctr_cont.comp (Rect.srun_cont 0 _ 0))).measurable) (C := d) (fun c x => (co_le _ _).trans (ctr_le _)) fun x z => (pair_co _ _).symm

include hβ in
/-- **Doubling the distance of the lines.** -/
theorem sl_double (r s : ℕ) : sl G S β (2 * r + 2 * s + 3) (r + 1) ^ 2 ≤ sl G S β (2 * r + 2 * s + 3) (r + 1 + r + 1) * ((d : ℝ) ^ 2 * ∫ x, pw (sHaarG G (S := S)) (fun x y => kernel β x y) (2 * r + 2 * s + 3) x x ∂(sHaarG G (S := S))) := by
  have h := double (μ := sHaarG G (S := S)) (ker (G := G) (S := S) hβ) (ker hβ) (m := ff) (fun c => ((co_cont c).comp (ctr_cont.comp (Rect.srun_cont 0 _ 0))).measurable) (C := d) (fun c x => (co_le _ _).trans (ctr_le _)) (d := (d : ℝ) ^ 2)
    (fun x => by
      have := pair_co (srun x 0 0 (S 0)) (srun x 0 0 (S 0))
      simp_rw [← sq] at this
      exact this.symm.le.trans ((le_abs_self _).trans (pair_le _ _))) r s
  rw [← sl_glued hβ (m := 2 * r + 2 * s + 3) (by omega), ← sl_glued hβ (m := 2 * r + 2 * s + 3) (by omega), show r + 1 + s + 1 + (r + 1 + s) = 2 * r + 2 * s + 3 by omega] at h
  exact h

section Odd
variable {z : G.carrier} (hz : ∀ g, z * g = g * z)

lemma step0 (y : SSite S) (i : ℕ) (h : y 0 = (i : ZMod (S 0))) : sshift y 0 0 = ((i + 1 : ℕ) : ZMod (S 0)) := by
  unfold sshift; rw [if_pos rfl, h]; push_cast; rfl

lemma last0 {i : ℕ} (h : i < S 0) : ((i : ZMod (S 0)) = -1) ↔ i + 1 = S 0 := by
  rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_one (R := ZMod (S 0)), ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact ⟨fun hd => le_antisymm h (Nat.le_of_dvd (Nat.succ_pos i) hd), fun e => e ▸ dvd_rfl⟩

lemma cen (V : SConfigG G S) (y : SSite S) {i : ℕ} (h : i < S 0) (hy : y 0 = (i : ZMod (S 0))) : center 0 z V (y, 0) = (if i + 1 = S 0 then z else 1) * V (y, 0) := by
  show (if (0 : Fin 3) = 0 ∧ y 0 = -1 then z else 1) * V (y, 0) = _
  rw [hy]
  exact congrArg (· * _) (if_congr (by rw [last0 h]; simp) rfl rfl)

lemma srun_before (V : SConfigG G S) (b : ℕ) : ∀ (y : SSite S) (i : ℕ), y 0 = (i : ZMod (S 0)) → i + b < S 0 → srun (center 0 z V) y 0 b = srun V y 0 b := by
  induction b with
  | zero => intro y i _ _; rfl
  | succ b ih =>
    intro y i hy h
    show center 0 z V (y, 0) * srun (center 0 z V) (sshift y 0) 0 b = V (y, 0) * srun V (sshift y 0) 0 b
    rw [ih _ (i + 1) (step0 y i hy) (by omega), cen V y (by omega) hy, if_neg (by omega), one_mul]

include hz in
lemma srun_center (V : SConfigG G S) (b : ℕ) : ∀ (y : SSite S) (i : ℕ), y 0 = (i : ZMod (S 0)) → i + (b + 1) = S 0 → srun (center 0 z V) y 0 (b + 1) = z * srun V y 0 (b + 1) := by
  induction b with
  | zero =>
    intro y i hy h
    show center 0 z V (y, 0) * 1 = z * (V (y, 0) * 1)
    rw [cen V y (by omega) hy, if_pos (by omega), mul_assoc]
  | succ b ih =>
    intro y i hy h
    show center 0 z V (y, 0) * srun (center 0 z V) (sshift y 0) 0 (b + 1) = z * (V (y, 0) * srun V (sshift y 0) 0 (b + 1))
    rw [ih _ (i + 1) (step0 y i hy) (by omega), cen V y (by omega) hy, if_neg (by omega), one_mul, ← mul_assoc, ← hz, mul_assoc]

variable (neg : (z : Matrix (Fin d) (Fin d) ℂ) = -1)

include hz neg in
lemma ob_odd (x w : SConfigG G S) : ob (center 0 z x) w = -ob x w := by
  have h0 : 0 < S 0 := Nat.pos_of_ne_zero (NeZero.ne _)
  have e := srun_center hz x (S 0 - 1) 0 0 (by simp) (by omega)
  rw [show S 0 - 1 + 1 = S 0 by omega] at e
  unfold ob pair
  rw [e]
  have : ctr (z * srun x 0 0 (S 0)) = -ctr (srun x 0 0 (S 0)) := by unfold ctr; rw [Submonoid.coe_mul, neg, neg_one_mul, Matrix.trace_neg]
  rw [this, neg_mul, Complex.neg_re]

include hβ hz neg in
/-- **Two lines are bounded by the cost of the twist.** -/
theorem sl_odd (R : ℕ) : sl G S β (R + 1 + R) (R + 1) ^ 2 ≤ 2 * ((d : ℝ) ^ 2) ^ 2 * YMGap.Odd.cost (sHaarG G (S := S)) (fun x y => kernel β x y) (R + 1 + R) (center 0 z) * ∫ x, pw (sHaarG G (S := S)) (fun x y => kernel β x y) (R + 1 + R) x x ∂(sHaarG G (S := S)) := by
  rw [sl_duo hβ rfl]
  exact YMGap.Odd.odd_bound (ker hβ) (center_pres 0 z) (center_kernel hz 0) R ob_cont.measurable (fun x z => pair_le _ _) (ob_odd hz neg)
end Odd
end YMGap.Polar
end
#print axioms YMGap.Polar.sl_double
#print axioms YMGap.Polar.sl_odd

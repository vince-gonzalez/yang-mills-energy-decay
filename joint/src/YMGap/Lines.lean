import YMGap.Close
import YMGap.Trail
import YMGap.Color

/-! # The rectangle on the lattice

The integral of the trace around a rectangle in a plane with the time, written with the kernels of the steps in time. Twice the side in time bounds the square. Half the time of the box is bounded by two lines around the box. -/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Paths YMGap.Glue YMGap.Trail YMGap.Color YMGap.Base YMGap.Close
noncomputable section
namespace YMGap.Rect

attribute [local irreducible] pw tot wind st hol haarConfigG sHaarG tHaarG

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

lemma srun_cont (k : Fin 3) (b : ℕ) : ∀ y : SSite S, Continuous fun V : SConfigG G S => srun V y k b := by
  induction b with
  | zero => intro y; exact continuous_const
  | succ b ih => intro y; exact (continuous_apply (y, k)).mul (ih _)

/-- The trace around the rectangle with the sides `g y`, `z`, `g y'`, `x`. -/
def obs (y : SSite S) (k : Fin 3) (b : ℕ) (x z : SConfigG G S) (g : TConfigG G S) : ℝ := reTrG G (g y * srun z y k b * (g (swalk y k b))⁻¹ * (srun x y k b)⁻¹)

variable (y : SSite S) (k : Fin 3) (b : ℕ)

lemma obs_cont : Continuous fun p : (SConfigG G S × SConfigG G S) × TConfigG G S => obs y k b p.1.1 p.1.2 p.2 := by
  unfold obs
  have h1 : Continuous fun p : (SConfigG G S × SConfigG G S) × TConfigG G S => srun p.1.2 y k b := (srun_cont k b y).comp (continuous_snd.comp continuous_fst)
  have h2 : Continuous fun p : (SConfigG G S × SConfigG G S) × TConfigG G S => srun p.1.1 y k b := (srun_cont k b y).comp (continuous_fst.comp continuous_fst)
  have h3 : ∀ q : SSite S, Continuous fun p : (SConfigG G S × SConfigG G S) × TConfigG G S => p.2 q := fun q => (continuous_apply q).comp continuous_snd
  exact continuous_reTr.comp (((h3 y).mul h1).mul (h3 _).inv |>.mul h2.inv)

lemma reTr_le (u : G.carrier) : |reTrG G u| ≤ d := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  exact (Finset.sum_le_sum fun i _ => en_le u i i).trans_eq (by simp)

/-- The integral of the trace around the rectangle with `a` links in time and `b` links in direction `k`. -/
def rl (β : ℝ) (m : ℕ) (y : SSite S) (k : Fin 3) (a b : ℕ) : ℝ := ∫ U : GaugeConfig G (RTorus (m + 1) S), boltz β U * reTrG G (loop U ((0, y) : RTorus (m + 1) S) 0 k.succ a b) ∂(haarConfigG G (Site := RTorus (m + 1) S))

lemma path_zero {m : ℕ} (U : GaugeConfig G (RTorus (m + 1) S)) : (path U 0).1 = sliceV U 0 := rfl

lemma walk_zero (m R : ℕ) : walk ((0, y) : RTorus (m + 1) S) 0 R = (((R : ℕ) : ZMod (m + 1)), y) := by
  have h := walk_time (m := m) y R 0
  rw [zero_add, Nat.cast_zero] at h
  exact h

lemma loop_obs {m R : ℕ} (h : R + 1 < m + 1) (o : SConfigG G S × TConfigG G S) (U : GaugeConfig G (RTorus (m + 1) S)) :
    reTrG G (loop U ((0, y) : RTorus (m + 1) S) 0 k.succ (R + 1) b) = obs y k b (path U 0).1 (at' o (path U) (R + 1)).1 (hol o (R + 1) (path U)) := by
  have e1 := walk_zero (S := S) y m (R + 1)
  have e2 := walk_space (m := m) (S := S) 0 k b y
  have e3 := run_space U ((R + 1 : ℕ) : ZMod (m + 1)) k b y
  have e4 := run_space U 0 k b y
  have e5 := run_hol o U y h.le
  have e6 := run_hol o U (swalk y k b) h.le
  have e7 := congrArg Prod.fst (at_path o U h)
  unfold loop obs
  rw [e1, e2, e3, e4, e5, e6, e7, path_zero]

variable (hβ : 0 ≤ β)

/-- The base point of the paths. -/
def oo : SConfigG G S × TConfigG G S := (1, 1)

include hβ in
/-- The rectangle with the kernels. -/
lemma rl_paths (n R : ℕ) : rl (G := G) β (n + 1 + R) y k (R + 1) b =
    ∫ x, ∫ z, ∫ g, tot (sHaarG G (S := S)) (tHaarG G (S := S)) (sk β) R x z g * obs y k b x z g * pw (sHaarG G (S := S)) (kk (tHaarG G (S := S)) (sk β)) n z x ∂(tHaarG G (S := S)) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := by
  have hs := sk_stp (G := G) (S := S) hβ
  have mO := (obs_cont (G := G) y k b).measurable
  have e : rl (G := G) β (n + 1 + R) y k (R + 1) b = ∫ U, clo (sk β) oo (n + 1 + R) (R + 1) (obs y k b) (path U) ∂(haarConfigG G (Site := RTorus (n + 1 + R + 1) S)) := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show boltz β U * _ = wt (sk β) (n + 1 + R) (path U) (path U 0).1 * _
    rw [loop_obs y k b (by omega) oo U, boltz_wt]
  rw [e, path_int (clo_m hs oo _ _ mO)]
  exact clo_part hs oo n R mO fun x z g => reTr_le _

/-- The line in the slice, moved by a gauge transformation. -/
def mv (p : SConfigG G S × TConfigG G S) : G.carrier := p.2 y * srun p.1 y k b * (p.2 (swalk y k b))⁻¹

lemma mv_cont : Continuous (mv (G := G) y k b) := by
  have h3 : ∀ q : SSite S, Continuous fun p : SConfigG G S × TConfigG G S => p.2 q := fun q => (continuous_apply q).comp continuous_snd
  exact ((h3 y).mul ((srun_cont k b y).comp continuous_fst)).mul (h3 _).inv

/-- The entries of the line. -/
def mm (c : Ix d) (p : SConfigG G S × TConfigG G S) : ℝ := co c.2.2 (en (mv y k b p) c.1 c.2.1)

lemma mm_meas (c : Ix d) : Measurable (mm (G := G) y k b c) := ((co_cont _).comp ((en_cont _ _).comp (mv_cont y k b))).measurable

lemma mm_le (c : Ix d) (p : SConfigG G S × TConfigG G S) : |mm y k b c p| ≤ 1 := (co_le _ _).trans (en_le _ _ _)

lemma reTr_conj (a u : G.carrier) : reTrG G (a * u * a⁻¹) = reTrG G u := by
  unfold reTrG
  simp only [Submonoid.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, UGroup.coe_inv, G.star_mul_self, Matrix.one_mul]

lemma shuffle {Γ : Type*} [Group Γ] (a a' g g' u v : Γ) : a * g * u * (a' * g')⁻¹ * (a * v * a'⁻¹)⁻¹ = a * (g * u * g'⁻¹ * v⁻¹) * a⁻¹ := by
  group

lemma mm_obs (x z : SConfigG G S) (a g : TConfigG G S) : ∑ c : Ix d, mm y k b c (x, a) * mm y k b c (z, a * g) = obs y k b x z g := by
  have h := dot (mv y k b (z, a * g)) (mv y k b (x, a))
  have e : ∑ c : Ix d, mm y k b c (x, a) * mm y k b c (z, a * g) = ∑ c : Ix d, co c.2.2 (en (mv y k b (z, a * g)) c.1 c.2.1) * co c.2.2 (en (mv y k b (x, a)) c.1 c.2.1) := Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [e, h]
  unfold obs
  rw [← reTr_conj (a y) (g y * _ * _ * _)]
  exact congrArg (reTrG G) (shuffle (a y) (a (swalk y k b)) (g y) (g (swalk y k b)) (srun z y k b) (srun x y k b))

end YMGap.Rect
end
#print axioms YMGap.Rect.mm_obs
#print axioms YMGap.Rect.rl_paths

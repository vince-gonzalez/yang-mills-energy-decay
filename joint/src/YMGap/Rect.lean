import YMGap.Lines

/-! # Doubling a rectangle, and half the time of the box -/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Paths YMGap.Glue YMGap.Trail YMGap.Color YMGap.Base YMGap.Close
noncomputable section
namespace YMGap.Rect

attribute [local irreducible] pw tot wind st hol haarConfigG sHaarG tHaarG pair ee

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ} (y : SSite S) (k : Fin 3) (b : ℕ) (hβ : 0 ≤ β)

include hβ in
/-- The rectangle as two glued kernels. -/
theorem rl_glued {m n R : ℕ} (h : m = n + 1 + R) : rl (G := G) β m y k (R + 1) b =
    glued ((sHaarG G (S := S)).prod (tHaarG G (S := S))) (jj (sk β)) (up (kk (tHaarG G (S := S)) (sk β))) (mm (G := G) y k b) R n := by
  subst h
  rw [rl_paths y k b hβ]
  exact clo_glued (sk_stp hβ) n R (mm_meas y k b) (mm_le y k b) (mm_obs y k b)

/-- The sum over the states. -/
def zt (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) (m : ℕ) : ℝ := st (sHaarG G (S := S)) (tHaarG G (S := S)) (sk β) m

include hβ in
/-- **Doubling the side in time.** -/
theorem rl_double (r s : ℕ) : rl (G := G) β (2 * r + 2 * s + 3) y k (r + 1) b ^ 2 ≤ rl (G := G) β (2 * r + 2 * s + 3) y k (r + 1 + r + 1) b * (d * zt G S β (2 * r + 2 * s + 3)) := by
  have hs := sk_stp (G := G) (S := S) hβ
  have h := double (μ := (sHaarG G (S := S)).prod (tHaarG G (S := S))) (jj_ker hs) (up_ker (kk_ker (ν := tHaarG G (S := S)) hs)) (mm_meas (G := G) y k b) (mm_le y k b) (d := (d : ℝ)) (fun p => (dot_self (mv y k b p)).le) r s
  rw [st_up hs, ← rl_glued y k b hβ (m := 2 * r + 2 * s + 3) (by omega), ← rl_glued y k b hβ (m := 2 * r + 2 * s + 3) (by omega), show r + 1 + s + 1 + (r + 1 + s) = 2 * r + 2 * s + 3 by omega] at h
  exact h

/-- The integral with the traces along two lines around the box in time. -/
def tl (β : ℝ) (m : ℕ) (y y' : SSite S) : ℝ := ∫ U : GaugeConfig G (RTorus (m + 1) S), boltz β U * pair (run U ((0, y) : RTorus (m + 1) S) 0 (m + 1)) (run U ((0, y') : RTorus (m + 1) S) 0 (m + 1)) ∂(haarConfigG G (Site := RTorus (m + 1) S))

omit [∀ k, NeZero (S k)] in
lemma at_meas (y : SSite S) : Measurable fun g : TConfigG G S => g y := measurable_pi_apply y

lemma meas_two {Y Γ : Type*} [MeasurableSpace Y] [MeasurableSpace Γ] {F : Γ → Γ → ℝ} (hF : Measurable fun q : Γ × Γ => F q.1 q.2) {f g : Y → Γ} (hf : Measurable f) (hg : Measurable g) : Measurable fun v => F (f v) (g v) :=
  hF.comp (hf.prodMk hg)

lemma pair_meas (y y' : SSite S) : Measurable fun g : TConfigG G S => pair (g y) (g y') := by
  have a : Measurable fun q : G.carrier × G.carrier => pair q.1 q.2 := pair_cont.measurable
  exact meas_two a (at_meas y) (at_meas y')

lemma ee_meas (c : Jx d) (y y' : SSite S) : Measurable fun g : TConfigG G S => ee c (g y) (g y') := by
  have a : Measurable fun q : G.carrier × G.carrier => ee c q.1 q.2 := (ee_cont c).measurable
  exact meas_two a (at_meas y) (at_meas y')

include hβ in
lemma tl_wind (m : ℕ) (y' : SSite S) : tl (G := G) β m y y' = wind (sHaarG G (S := S)) (tHaarG G (S := S)) (sk β) m fun g => pair (g y) (g y') := by
  have hs := sk_stp (G := G) (S := S) hβ
  have mP : Measurable fun g : TConfigG G S => pair (g y) (g y') := pair_meas y y'
  have e : tl (G := G) β m y y' = ∫ U, clo (sk β) oo m (m + 1) (fun _ _ g => pair (g y) (g y')) (path U) ∂(haarConfigG G (Site := RTorus (m + 1) S)) := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show boltz β U * _ = wt (sk β) m (path U) (path U 0).1 * _
    rw [run_hol oo U y le_rfl, run_hol oo U y' le_rfl, boltz_wt]
  rw [e, path_int (clo_m hs oo _ _ (mP.comp measurable_snd))]
  exact clo_whole hs oo m mP fun g => pair_le _ _

include hβ in
/-- **Half the time of the box.** -/
theorem rl_half (R : ℕ) : rl (G := G) β (R + 1 + R) y k (R + 1) b ^ 2 ≤ tl (G := G) β (R + 1 + R) y (swalk y k b) * ((d : ℝ) ^ 2 * zt G S β (R + 1 + R)) := by
  have hs := sk_stp (G := G) (S := S) hβ
  have mP : Measurable fun g : TConfigG G S => pair (g y) (g (swalk y k b)) := pair_meas y _
  have h := half (μ := sHaarG G (S := S)) (ν := tHaarG G (S := S)) hs R (u := fun c x z => uu c (srun z y k b) (srun x y k b)) (e := fun c g => ee c (g y) (g (swalk y k b))) (χ := fun g => pair (g y) (g (swalk y k b)))
    (fun c => ((uu_cont c).comp (((srun_cont k b y).comp continuous_snd).prodMk ((srun_cont k b y).comp continuous_fst))).measurable) (fun c => ee_meas c y _) mP
    (C := (d : ℝ) ^ 2 + 1) (by nlinarith [sq_nonneg (d : ℝ)]) (fun c x z => (uu_le c _ _).trans (by nlinarith [sq_nonneg (d : ℝ)])) (fun c g => (ee_le c _ _).trans (by nlinarith [sq_nonneg (d : ℝ)])) (fun g => (pair_le _ _).trans (by linarith))
    (D := (d : ℝ) ^ 2) (fun x z => (short _ _).le) (fun g h => long _ _ _ _)
  rw [← tl_wind y hβ] at h
  simp_rw [rect] at h
  have e := rl_paths (G := G) y k b hβ R R
  unfold obs at e
  rw [← e] at h
  unfold zt st
  exact h

end YMGap.Rect
end
#print axioms YMGap.Rect.rl_double
#print axioms YMGap.Rect.rl_half

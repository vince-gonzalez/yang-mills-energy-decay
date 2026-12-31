import YMGap.Definitions
import YMGap.JointBound
import YMGap.MeanZero
import YMGap.SpatialDecayGap
import YMGap.WardDecay
import YMGap.DimGap

open OpenAI YangMills
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace YMGap.FullGap

open YMGap.WardDecay

section Rigid

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma up_full (hT : T.Axioms) (v : H.carrier) : T.energyMomentum.projection {p | (0 : ℝ) ≤ p 3} v = v := by
  have hS : MeasurableSet {p : Spacetime | (0 : ℝ) ≤ p 3} := measurableSet_le measurable_const (by fun_prop)
  have h0 : T.energyMomentum.projection {p | (0 : ℝ) ≤ p 3}ᶜ v = 0 := by
    refine YMGap.MeanZero.projection_zero _ hS.compl (measure_eq_zero_iff_ae_notMem.2
      ((YMGap.MeanZero.ae_cone T hT v).mono fun p hp h => h ((norm_nonneg (spatial p)).trans hp)))
  have h1 := T.energyMomentum.countablyAdditive (fun i => if i = 0 then {p | (0 : ℝ) ≤ p 3} else if i = 1 then {p | (0 : ℝ) ≤ p 3}ᶜ else ∅)
    (fun i => by
      split_ifs
      · exact hS
      · exact hS.compl
      · exact MeasurableSet.empty)
    (by
      intro i j hij
      simp only [Function.onFun]
      split_ifs <;> first
        | exact disjoint_compl_right
        | exact disjoint_compl_left
        | exact disjoint_bot_left
        | exact disjoint_bot_right
        | omega) v
  have h2 : (⋃ i : ℕ, if i = 0 then {p : Spacetime | (0 : ℝ) ≤ p 3} else if i = 1 then {p | (0 : ℝ) ≤ p 3}ᶜ else ∅) = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
    by_cases hp : p ∈ {p : Spacetime | (0 : ℝ) ≤ p 3}
    · exact ⟨0, by simpa using hp⟩
    · exact ⟨1, by simpa using hp⟩
  rw [h2, T.energyMomentum.univ] at h1
  have h3 := h1.unique (hasSum_single (f := fun i : ℕ => T.energyMomentum.projection (if i = 0 then {p | (0 : ℝ) ≤ p 3} else if i = 1 then {p | (0 : ℝ) ≤ p 3}ᶜ else ∅) v) 0 fun i hi => by
    by_cases h : i = 1
    · subst h; simpa using h0
    · simp only [hi, h, if_false, T.energyMomentum.empty]; rfl)
  simpa using h3.symm

/-- A matrix element of the time translations which vanishes for a short time vanishes always. -/
lemma time_zero (hT : T.Axioms) (φ ψ : H.carrier) {η : ℝ} (hη : 0 < η)
    (h : ∀ t : ℝ, |t| < η → inner ℂ φ (T.translations.operator (tpt t) ψ) = 0) (t : ℝ) :
    inner ℂ φ (T.translations.operator (tpt t) ψ) = 0 := by
  obtain ⟨F, Θ, hΘ, -, hF⟩ := YMGap.MeanZero.mat_hol0 T hT φ ψ le_rfl (up_full T hT φ) (up_full T hT ψ)
  have hF' : ∀ t : ℝ, F t = inner ℂ φ (T.translations.operator (tpt t) ψ) := hF
  let U : Set ℂ := {w | 0 < w.im}
  let K : Set ℂ := {w | 0 ≤ w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUK : U ⊆ K := fun w hw => (show 0 < w.im from hw).le
  let g : ℂ → ℂ := fun w => Θ w - Θ 0
  have hgK : ContinuousOn g K := fun w hw => (hΘ w hw).continuousWithinAt.sub continuousWithinAt_const
  have hgU : DifferentiableOn ℂ g U := fun w hw =>
    (((hΘ w (hUK hw)).mono hUK).differentiableWithinAt).sub_const _
  have hreal : ∀ s : ℝ, |s| < η → Θ s = Θ 0 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Θ s) (F s) s := fun s => by
      have h1 := HasDerivWithinAt.scomp_of_eq (h := fun s : ℝ => (s : ℂ)) (s := univ) s (hΘ (s : ℂ) (by simp))
        (Complex.ofRealCLM.hasDerivAt.hasDerivWithinAt) (fun u _ => by simp) rfl
      rw [hasDerivWithinAt_univ] at h1
      simpa [Function.comp_def] using h1
    intro s hs
    have h2 := (convex_ball (0 : ℝ) η).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun s : ℝ => Θ s)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (fun s hs => by
        rw [fderivWithin_of_isOpen isOpen_ball hs]
        have h3 := (hd s).hasFDerivAt.fderiv
        rw [h3, hF', h s (by simpa [Real.norm_eq_abs] using hs)]
        ext; simp) (x := s) (y := 0) (by simpa [Real.norm_eq_abs] using hs) (by simpa using hη)
    simpa using h2
  have hz : ∀ δ : ℝ, 0 < δ → 4 * δ + 4 * δ ^ 2 < η ^ 2 → g (δ * Complex.I) = 0 := fun δ hδ hd => by
    refine YMGap.MeanZero.zero_above hδ (fun w hw _ => hw) hgU hU fun w hw hn => ?_
    have hr : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw])
    have h1 : |w.re| < η := by
      refine abs_lt_of_sq_lt_sq ?_ hη.le
      have h2 : ‖w + Complex.I‖ ^ 2 = w.re ^ 2 + 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [hw]; ring
      have h3 : ‖w + Complex.I‖ ^ 2 ≤ (1 + 2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith
    have h2 : g w = 0 := by simp only [g]; rw [hr, hreal _ h1, sub_self]
    have h3 := (hgK w hw.ge).mono hUK
    rw [ContinuousWithinAt, h2] at h3
    exact h3
  have hne : ∃ᶠ w in 𝓝[≠] (Complex.I * (min 1 (η ^ 2 / 16) : ℝ)), g w = 0 := by
    set δ := min 1 (η ^ 2 / 16) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have h1 : Tendsto (fun s : ℝ => Complex.I * ((s : ℝ) : ℂ)) (𝓝[<] δ) (𝓝[≠] (Complex.I * (δ : ℝ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun s : ℝ => Complex.I * (s : ℂ)).tendsto δ).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs h2
      have h3 := mul_left_cancel₀ Complex.I_ne_zero h2
      exact (ne_of_lt hs) (by exact_mod_cast h3)
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hδ0)] with s hs hs0
    have hs' : s < δ := hs
    have hs0' : 0 < s := hs0
    have a1 : δ ≤ 1 := min_le_left _ _
    have a2 : δ ≤ η ^ 2 / 16 := min_le_right _ _
    rw [mul_comm]
    exact hz s hs0' (by nlinarith [sq_nonneg s, sq_pos_of_pos hη])
  have hδ0 : 0 < min 1 (η ^ 2 / 16) := lt_min one_pos (by positivity)
  have hg0 : EqOn g 0 U := (hgU.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero
    ((convex_halfSpace_im_gt 0).isPreconnected) (by change 0 < (Complex.I * _).im; simpa using hδ0) hne
  have hg1 : ∀ w ∈ K, g w = 0 := fun w hw => by
    have hcl : w ∈ closure U := by rw [Complex.closure_setOf_lt_im]; exact hw
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine tendsto_nhds_unique ((hgK w hw).mono hUK) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv using (hg0 hv).symm
  have h5 : HasDerivWithinAt Θ 0 K t := by
    refine (hasDerivWithinAt_const (t : ℂ) K (Θ 0)).congr (fun w hw => sub_eq_zero.1 (hg1 w hw)) (sub_eq_zero.1 (hg1 t (by simp [K])))
  have h6 : UniqueDiffWithinAt ℂ K (t : ℂ) := by
    have h7 : UniqueDiffWithinAt ℝ K (t : ℂ) := uniqueDiffWithinAt_convex (convex_halfSpace_im_ge 0)
      ⟨Complex.I, by rw [mem_interior_iff_mem_nhds]; exact mem_of_superset (hU.mem_nhds (by simp [U])) hUK⟩ (subset_closure (by simp [K]))
    exact h7.mono_field
  rw [← hF', ← h6.eq_deriv _ h5 (hΘ t (by simp))]

/-- A symmetry moves a matrix element of the translations. -/
lemma sym_inner (g : T.poincare.Symmetry) (φ ψ : H.carrier) (y : Spacetime) :
    inner ℂ (T.poincare.onStates g φ) (T.translations.operator ((T.poincare.coordinates g).1.val.val y) (T.poincare.onStates g ψ)) =
      inner ℂ φ (T.translations.operator y ψ) := by
  have h1 : T.translations.operator ((T.poincare.coordinates g).1.val.val y) (T.poincare.onStates g ψ) =
      T.poincare.onStates g (T.translations.operator y ψ) := by
    rw [← T.translationCompatibility, ← T.translationCompatibility]
    have := congrArg T.poincare.onStates (YMGap.SpatialDecayGap.translate_conj T.poincare g _ y rfl)
    rw [T.poincare.composition, T.poincare.composition] at this
    exact DFunLike.congr_fun this ψ
  rw [h1, inner_of_norm _ (T.poincare.unitary g)]

/-- A matrix element which vanishes at large distance along one axis vanishes. -/
lemma far_zero (hT : T.Axioms) (φ ψ : H.carrier) {R1 : ℝ}
    (h : ∀ R t : ℝ, R1 ≤ |R| → |t| < 1 → inner ℂ φ (T.translations.operator (spt R + tpt t) ψ) = 0) :
    inner ℂ φ ψ = 0 := by
  have hadd : ∀ (x y : Spacetime), T.translations.operator (x + y) ψ = T.translations.operator y (T.translations.operator x ψ) := fun x y => by
    rw [add_comm, ← T.translations.add]; rfl
  have h1 : ∀ R t : ℝ, R1 ≤ |R| → inner ℂ φ (T.translations.operator (spt R + tpt t) ψ) = 0 := fun R t hR => by
    rw [hadd]
    exact time_zero T hT φ _ one_pos (fun t ht => by rw [← hadd]; exact h R t hR ht) t
  have hb : (0 : ℝ) < 5 / 4 := by norm_num
  have hab : (5 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2 = 1 := by norm_num
  let g := bst T hb hab
  have hg : (T.poincare.coordinates g).1.val.val = boostMap (3 / 4) (5 / 4) := by
    rw [show T.poincare.coordinates g = _ from bst_coord T hb hab]; rfl
  let y : ℝ → Spacetime := fun s => boostMap (-(3 / 4)) (5 / 4) (tpt s)
  have hy : ∀ s, y s = spt (-(3 / 4) * s) + tpt (5 / 4 * s) := fun s => by
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [y]; rw [boost0]; simp [spt, tpt]
    · simp only [y]; rw [boost1]; simp [spt, tpt]
    · simp only [y]; rw [boost2]; simp [spt, tpt]
    · simp only [y]; rw [boost3]; simp [spt, tpt]
  have hgy : ∀ s, (T.poincare.coordinates g).1.val.val (y s) = tpt s := fun s => by
    rw [hg]; exact boost_inv hab _
  let S := (|R1| + 1) * (4 / 3) + 1
  have hS : 0 ≤ S := by positivity
  have h2 : ∀ s : ℝ, |s| < 1 → inner ℂ (T.poincare.onStates g φ) (T.translations.operator (tpt s)
      (T.translations.operator (tpt S) (T.poincare.onStates g ψ))) = 0 := fun s hs => by
    have e : T.translations.operator (tpt s) (T.translations.operator (tpt S) (T.poincare.onStates g ψ)) =
        T.translations.operator (tpt (S + s)) (T.poincare.onStates g ψ) := by
      have h3 : (tpt (S + s) : Spacetime) = tpt s + tpt S := by
        refine ext4 ?_ ?_ ?_ ?_ <;> simp [tpt, add_comm]
      rw [h3, ← T.translations.add]; rfl
    rw [e, ← hgy, sym_inner T, hy]
    refine h1 _ _ ?_
    have h4 : |R1| + 1 ≤ 3 / 4 * (S + s) := by
      have := (abs_lt.1 hs).1
      simp only [S]; linarith
    rw [neg_mul, abs_neg]
    exact (le_abs_self R1).trans (by linarith [le_abs_self (3 / 4 * (S + s))])
  have h5 := time_zero T hT _ _ one_pos h2 (-S)
  have e : T.translations.operator (tpt (-S)) (T.translations.operator (tpt S) (T.poincare.onStates g ψ)) = T.poincare.onStates g ψ := by
    have h3 : (tpt (-S) + tpt S : Spacetime) = 0 := by
      refine ext4 ?_ ?_ ?_ ?_ <;> simp [tpt]
    have h4 := DFunLike.congr_fun (T.translations.add (tpt (-S)) (tpt S)) (T.poincare.onStates g ψ)
    rw [h3, T.translations.identity] at h4
    exact h4
  rwa [e, inner_of_norm _ (T.poincare.unitary g)] at h5

/-- A field passes through a word at spacelike distance. -/
lemma app_comm (hT : T.Axioms) (l : L.carrier) (f : YangMills.TestFunction) {w : List (L.carrier × YangMills.TestFunction)}
    (h : ∀ a ∈ w, FieldSystem.SpacelikeSeparated f a.2) (ψ : T.fields.domain) :
    T.fields.field l f (app T w ψ) = app T w (T.fields.field l f ψ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change T.fields.field l f (T.fields.field a.1 a.2 (app T w ψ)) = T.fields.field a.1 a.2 (app T w (T.fields.field l f ψ))
    rw [hT.w3.locality _ _ _ _ (h a List.mem_cons_self), ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

lemma app_swap (hT : T.Axioms) {p q : List (L.carrier × YangMills.TestFunction)}
    (h : ∀ a ∈ p, ∀ c ∈ q, FieldSystem.SpacelikeSeparated a.2 c.2) (ψ : T.fields.domain) :
    app T p (app T q ψ) = app T q (app T p ψ) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change T.fields.field a.1 a.2 (app T p (app T q ψ)) = app T q (T.fields.field a.1 a.2 (app T p ψ))
    rw [ih fun c hc => h c (List.mem_cons_of_mem _ hc), app_comm T hT _ _ (h a List.mem_cons_self)]

/-- **The vacuum is separating**: a field which kills the vacuum kills every word. -/
theorem separating (hT : T.Axioms) {m : L.carrier}
    (hm : ∀ f : YangMills.TestFunction, HasCompactSupport (f : Spacetime → ℂ) → (T.fields.field m f T.fields.vacuum).1 = 0)
    {f : YangMills.TestFunction} (hf : HasCompactSupport (f : Spacetime → ℂ)) {w : List (L.carrier × YangMills.TestFunction)} (hw : Cs w) :
    (T.fields.field m f (app T w T.fields.vacuum)).1 = 0 := by
  obtain ⟨r, hr⟩ := word_bound (w := (m, f) :: w) (fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hf
    · exact hw a ha)
  have key : ∀ u : T.fields.domain, inner ℂ u.1 (T.fields.field m f (app T w T.fields.vacuum)).1 = 0 := fun u => by
    rw [flip_adj T hT]
    refine far_zero T hT _ _ (R1 := 2 * |r| + 2 * |r| + 2) fun R t hR ht => ?_
    rw [cov_app T hT _ w _ _ (vac_trans T hT _), ← flip_adj T hT, app_comm T hT, show T.fields.field m f T.fields.vacuum = 0 from Subtype.ext (hm f hf)]
    · have : app T (mv T (spt R + tpt t) w) 0 = 0 := by
        generalize mv T (spt R + tpt t) w = v
        induction v with
        | nil => rfl
        | cons a v ih => change T.fields.field a.1 a.2 (app T v 0) = 0; rw [ih, map_zero]
      rw [this]; exact inner_zero_right _
    · intro a ha x hx y hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      have h1 := hr (m, f) List.mem_cons_self x hx
      have h2 := hr c (List.mem_cons_of_mem _ hc) _ (sh_tsupport hy)
      have h3 := le_abs_self r
      have a1 := (coord_le x 0).trans h1
      have a2 := (coord_le x 3).trans h1
      have a3 := (coord_le _ 0).trans h2
      have a4 := (coord_le _ 3).trans h2
      have e1 : (y - (spt R + tpt t)) 0 = y 0 - R := by simp [spt, tpt]
      have e2 : (y - (spt R + tpt t)) 3 = y 3 - t := by simp [spt, tpt]
      rw [e1] at a3
      rw [e2] at a4
      apply spacelike_of_coord
      have b1 := abs_le.1 a1
      have b2 := abs_le.1 a2
      have b3 := abs_le.1 a3
      have b4 := abs_le.1 a4
      have b5 := abs_lt.1 ht
      have c1 : |x 3 - y 3| < 2 * |r| + 1 := abs_lt.2 ⟨by linarith [b2.1, b4.2, b5.2], by linarith [b2.2, b4.1, b5.1]⟩
      refine c1.trans_le ?_
      rcases le_abs.1 hR with h | h
      · exact le_abs.2 (Or.inr (by linarith [b1.2, b3.1]))
      · exact le_abs.2 (Or.inl (by linarith [b1.1, b3.2]))
  have h1 : (T.fields.field m f (app T w T.fields.vacuum)).1 ∈ (T.fields.domain : Submodule ℂ H.carrier) := (T.fields.field m f (app T w T.fields.vacuum)).2
  exact inner_self_eq_zero.1 (key ⟨_, h1⟩)

/-- **Shifts along the axis act on words by moving the points.** -/
theorem word_shift (hT : T.Axioms)
    (hone : ∀ (R : ℝ) (l : L.carrier) (f : YangMills.TestFunction), HasCompactSupport (f : Spacetime → ℂ) →
      T.translations.operator (spt R) (T.fields.field l f T.fields.vacuum).1 = (T.fields.field l (sh (spt R) f) T.fields.vacuum).1)
    (R : ℝ) {w : List (L.carrier × YangMills.TestFunction)} (hw : Cs w) :
    T.translations.operator (spt R) (app T w T.fields.vacuum).1 = (app T (shw R w) T.fields.vacuum).1 := by
  induction w with
  | nil => exact vac_trans T hT _
  | cons a w ih =>
    have hw' : Cs w := fun c hc => hw c (List.mem_cons_of_mem _ hc)
    have ha := hw a List.mem_cons_self
    let τ := T.poincare.onLabels (T.poincare.pureTranslation (spt R)) a.1
    have h1 : ∀ f : YangMills.TestFunction, HasCompactSupport (f : Spacetime → ℂ) →
        (T.fields.field (τ - a.1) f T.fields.vacuum).1 = 0 := fun f hf => by
      have e1 := hone R a.1 (sh (-spt R) f) (sh_cs hf _)
      rw [cov_field T hT (spt R) a.1 _ _ _ (vac_trans T hT _), sh_sh, add_neg_cancel, sh_zero] at e1
      rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
      exact sub_eq_zero.2 e1
    have h2 := separating T hT h1 (sh_cs ha (spt R)) (shw_cs hw' R)
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply] at h2
    exact (cov_field T hT (spt R) a.1 a.2 _ _ (ih hw')).trans (sub_eq_zero.1 h2)

end Rigid

section Words

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma adw_flip (hT : T.Axioms) (w : List (L.carrier × YangMills.TestFunction)) (A B : T.fields.domain) :
    inner ℂ (app T (adw T w) A).1 B.1 = inner ℂ A.1 (app T w B).1 := by
  rw [← inner_conj_symm, ← adw_inner T hT, inner_conj_symm]

/-- The charge moves a word on the vacuum. -/
lemma charge_word (hT : T.Axioms)
    (hone : ∀ (R : ℝ) {w : List (L.carrier × YangMills.TestFunction)}, Cs w →
      T.translations.operator (spt R) (app T w T.fields.vacuum).1 = (app T (shw R w) T.fields.vacuum).1)
    {θ : L.carrier} (hc : WardCharge T θ) {v w : List (L.carrier × YangMills.TestFunction)} {r ρ t : ℝ}
    (hv : Cs v) (hw : Cs w) (hr : ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ‖z‖ ≤ r) {n : ℕ} (hn : ρ + 2 * r + 2 ≤ n)
    (ht : |t| ≤ ρ) :
    HasDerivAt (fun s : ℝ => inner ℂ (app T v T.fields.vacuum).1
        (T.translations.operator (spt s) (app T w T.fields.vacuum).1))
      (inner ℂ T.fields.vacuum.1
          (app T (adw T v) (T.fields.field (lt T θ t) (sh (tpt t) (win n)) (app T w T.fields.vacuum))).1 -
        inner ℂ T.fields.vacuum.1
          (app T (adw T v) (app T w (T.fields.field (lt T θ t) (sh (tpt t) (win n)) T.fields.vacuum))).1) 0 := by
  refine (ward_at T (ward_move T hT hc t) (adw_cs T hv) hw hr hn ht).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change inner ℂ _ _ = inner ℂ _ _
  rw [hone s hw, adw_inner T hT]

/-- Two spacelike words on the vacuum are controlled by each word alone. -/
lemma two_norm_word (hT : T.Axioms) {p q : List (L.carrier × YangMills.TestFunction)}
    (h : ∀ a ∈ p, ∀ c ∈ q, FieldSystem.SpacelikeSeparated a.2 c.2) :
    ‖(app T p (app T q T.fields.vacuum)).1‖ ^ 2 ≤
      ‖(app T (adw T q) (app T q T.fields.vacuum)).1‖ * ‖(app T (adw T p) (app T p T.fields.vacuum)).1‖ := by
  have h' : ∀ a ∈ adw T p, ∀ c ∈ q, FieldSystem.SpacelikeSeparated a.2 c.2 := by
    intro a ha c hc x hx y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
    change x ∈ tsupport (conjugateTest d.2 : Spacetime → ℂ) at hx
    rw [conj_tsupport] at hx
    exact h d hd c hc x hx y hy
  have h1 : inner ℂ (app T p (app T q T.fields.vacuum)).1 (app T p (app T q T.fields.vacuum)).1 =
      inner ℂ (app T (adw T q) (app T q T.fields.vacuum)).1 (app T (adw T p) (app T p T.fields.vacuum)).1 := by
    rw [adw_inner T hT p, app_swap T hT h, app_swap T hT h', adw_flip T hT]
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (app T (adw T q) (app T q T.fields.vacuum)).1 (app T (adw T p) (app T p T.fields.vacuum)).1
  rw [← h1, inner_self_eq_norm_sq_to_K] at h2
  simpa using h2

lemma conj_spacelike {f k : YangMills.TestFunction} (h : FieldSystem.SpacelikeSeparated f k) :
    FieldSystem.SpacelikeSeparated k (conjugateTest f) := by
  intro x hx y hy
  rw [conj_tsupport] at hy
  have h1 := h y hy x hx
  have h2 : minkowskiSquare (x - y) = minkowskiSquare (y - x) := by
    unfold minkowskiSquare
    rw [spatial_sq, spatial_sq]
    change (x 3 - y 3) ^ 2 - ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) =
      (y 3 - x 3) ^ 2 - ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2)
    ring
  change minkowskiSquare (x - y) < 0
  rw [h2]; exact h1

/-- The two-point function of a word changes by exponentially little at distance `R`. -/
theorem change_small_word (hT : T.Axioms)
    (hone : ∀ (R : ℝ) {w : List (L.carrier × YangMills.TestFunction)}, Cs w →
      T.translations.operator (spt R) (app T w T.fields.vacuum).1 = (app T (shw R w) T.fields.vacuum).1)
    {θ : L.carrier} (hc : WardCharge T θ) {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (hK : 1 ≤ K) (hgrow : ∀ n : ℕ,
      ‖(T.fields.field θ (win n) T.fields.vacuum).1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K ∧
      ‖(T.fields.field (T.adjointLabel θ) (win n) T.fields.vacuum).1‖ ≤
        C * (2 * (n : ℝ) + 1) ^ K) {b : ℝ} (hb : 0 < b)
    (hgap : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field θ f T.fields.vacuum).1 = 0)
    (hgap' : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0)
    {w : List (L.carrier × YangMills.TestFunction)} {r : ℝ} (hr1 : 1 ≤ r) (hf : Cs w)
    (hr : ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ‖z‖ ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ) (n : ℕ) (d : ℂ),
      HasDerivAt (fun s : ℝ => inner ℂ (app T (shw (-R) w) T.fields.vacuum).1
        (T.translations.operator (spt s) (app T w T.fields.vacuum).1)) d 0 →
      16 * (r + 2) ≤ R → R / 8 + 2 * r + 2 ≤ n →
      (n : ℝ) ≤ R / 8 + 2 * r + 3 →
      ‖d‖ ≤
        B * (2 * (n : ℝ) + 1) ^ K * Real.exp (-(b * R / 16)) := by
  let Ω := T.fields.vacuum
  let N₁ := ‖(app T (adw T (adw T w)) (app T (adw T w) Ω)).1‖
  let N₂ := ‖(app T (adw T w) (app T w Ω)).1‖
  let A := N₁ * N₂ + 1
  have hN : 0 ≤ N₁ * N₂ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hroot : ∀ q : ℝ, 0 ≤ q → q ^ 2 ≤ N₁ * N₂ → q ≤ A := by
    intro q hq h
    simp only [A]
    nlinarith [sq_nonneg (q - 1)]
  have hnorm : ∀ {v : List (L.carrier × YangMills.TestFunction)}, Cs v → ∀ R : ℝ, ‖(app T (shw R v) Ω).1‖ = ‖(app T v Ω).1‖ := fun hv R => by
    rw [← hone R hv, T.translations.unitary]
  have hpair : ∀ {v : List (L.carrier × YangMills.TestFunction)}, Cs v → ∀ R : ℝ,
      ‖(app T (adw T (shw R v)) (app T (shw R v) Ω)).1‖ = ‖(app T (adw T v) (app T v Ω)).1‖ := fun {v} hv R => by
    have h1 : Cs (adw T v ++ v) := fun a ha => (List.mem_append.1 ha).elim (adw_cs T hv a) (hv a)
    have h2 := hnorm h1 R
    have h3 : shw R (adw T v ++ v) = adw T (shw R v) ++ shw R v := by rw [adw_shw]; exact List.map_append
    rwa [h3, app_append, app_append] at h2
  refine ⟨10 * (C * A + A * C), by positivity, fun R n d hw hR hn hn' => ?_⟩
  let ρ := R / 8
  have hρ : 2 * r + 4 ≤ ρ := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  let wR := shw (-R) w
  have hwR : Cs wR := shw_cs hf _
  have hfR : ∀ c ∈ wR, ∀ z ∈ tsupport (c.2 : Spacetime → ℂ), |z 0 + R| ≤ r ∧ |z 3| ≤ r := by
    intro c hc' z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc'
    have h1 := hr a ha _ (sh_tsupport hz)
    have h2 := (coord_le _ 0).trans h1
    have h3 := (coord_le _ 3).trans h1
    have e1 : (z - spt (-R)) 0 = z 0 + R := by simp [spt]
    have e2 : (z - spt (-R)) 3 = z 3 := by simp [spt]
    rw [e1] at h2
    rw [e2] at h3
    exact ⟨h2, h3⟩
  have hsep0 : ∀ a ∈ w, ∀ c ∈ wR, FieldSystem.SpacelikeSeparated a.2 c.2 := by
    intro a ha c hc' x hx y hy
    obtain ⟨h1, h2⟩ := hfR c hc' y hy
    have h3 := (coord_le x 0).trans (hr a ha x hx)
    have h4 := (coord_le x 3).trans (hr a ha x hx)
    apply spacelike_of_coord
    have h5 : |x 3 - y 3| ≤ 2 * r := (abs_sub _ _).trans (by linarith)
    refine h5.trans_lt (lt_abs.2 (Or.inl ?_))
    have := (abs_le.1 h1).2
    have := (abs_le.1 h3).1
    simp only [ρ] at hρ
    linarith
  have hadw : ∀ {v : List (L.carrier × YangMills.TestFunction)} {c}, c ∈ adw T v → ∃ a ∈ v, c.2 = conjugateTest a.2 := fun {v c} hc' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hc')
    exact ⟨a, ha, rfl⟩
  have hsep1 : ∀ a ∈ adw T wR, ∀ c ∈ w, FieldSystem.SpacelikeSeparated a.2 c.2 := by
    intro a ha c hc' x hx y hy
    obtain ⟨d, hd, e⟩ := hadw ha
    rw [e, conj_tsupport] at hx
    have h1 := conj_spacelike (hsep0 c hc' d hd) x hx y (by rw [conj_tsupport]; exact hy)
    exact h1
  have hsep1' : ∀ a ∈ adw T w, ∀ c ∈ wR, FieldSystem.SpacelikeSeparated a.2 c.2 := by
    intro a ha c hc' x hx y hy
    obtain ⟨d, hd, e⟩ := hadw ha
    rw [e, conj_tsupport] at hx
    exact hsep0 d hd c hc' x hx y hy
  have hsep2 : ∀ t : ℝ, |t| ≤ ρ → ∀ a ∈ adw T wR,
      FieldSystem.SpacelikeSeparated (sh (tpt t) (win n)) a.2 := by
    intro t ht a ha y hy x hx
    obtain ⟨c, hc', e⟩ := hadw ha
    rw [e, conj_tsupport] at hx
    obtain ⟨h1, h2⟩ := hfR c hc' x hx
    obtain ⟨h3, h4⟩ := win_tsupport hy
    apply spacelike_of_coord
    have h5 : |y 3 - x 3| ≤ (1 + ρ) + r := by
      refine (abs_sub _ _).trans (add_le_add ?_ h2)
      have e : y 3 = (y 3 - t) + t := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add h3 ht)
    refine h5.trans_lt (lt_abs.2 (Or.inl ?_))
    have := (abs_le.1 h1).2
    have := (abs_le.1 h4).1
    simp only [ρ] at hρ ⊢
    linarith
  let a₁ := app T (adw T wR) (app T w Ω)
  let a₂ := app T (adw T w) (app T wR Ω)
  let ξ := T.fields.field (T.adjointLabel θ) (conjugateTest (win n)) Ω
  let ζ := T.fields.field θ (win n) Ω
  have ha₁ : ‖a₁.1‖ ≤ A := by
    refine hroot _ (norm_nonneg _) ((two_norm_word T hT hsep1).trans (le_of_eq ?_))
    rw [mul_comm]
    congr 1
    simp only [wR]
    rw [adw_shw]
    exact hpair (adw_cs T hf) _
  have ha₂ : ‖a₂.1‖ ≤ A := by
    refine hroot _ (norm_nonneg _) ((two_norm_word T hT hsep1').trans (le_of_eq ?_))
    rw [mul_comm]
    congr 1
    exact hpair hf _
  have hmain := gaussian_cluster T hT hb hρ0 (ξ := ξ.1) (ζ := ζ.1) (a₁ := a₁.1) (a₂ := a₂.1)
    (D := d) (hgap' _) (hgap _) (by
      have h1 : inner ℂ ξ.1 Ω.1 = inner ℂ Ω.1 ζ.1 := (flip_adj T hT θ (win n) Ω Ω).symm
      have h2 : inner ℂ Ω.1 a₁.1 = inner ℂ (app T wR Ω).1 (app T w Ω).1 := (adw_inner T hT wR Ω _).symm
      have h3 : inner ℂ a₂.1 Ω.1 = inner ℂ (app T wR Ω).1 (app T w Ω).1 := adw_flip T hT w _ _
      rw [h1, h2, h3]
      ring) (by
      intro t ht
      have hw' := hw.unique (charge_word T hT hone hc hwR hf hr hn ht)
      rw [hw']
      have e2 : T.translations.operator (tpt t) ζ.1 =
          (T.fields.field (lt T θ t) (sh (tpt t) (win n)) Ω).1 :=
        cov_field T hT _ θ _ Ω Ω (vac_trans T hT _)
      rw [e2]
      congr 1
      · rw [← app_comm T hT _ _ (hsep2 t ht)]
        exact adj_move T hT θ (win n) t a₁
      · exact (adw_flip T hT w _ _).trans (adw_inner T hT wR Ω _))
  refine hmain.trans ?_
  have hξ : ‖ξ.1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K := by
    have : conjugateTest (win n) = win n := by
      ext x
      rw [conj_apply, win_apply, Complex.conj_ofReal]
    simp only [ξ, this]
    exact (hgrow n).2
  have hζ : ‖ζ.1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K := (hgrow n).1
  have hA : 0 ≤ A := by simp only [A]; linarith
  have he : -(b * ρ / 2) = -(b * R / 16) := by simp only [ρ]; ring
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have h1 : ‖ξ.1‖ * ‖a₁.1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K * A :=
    mul_le_mul hξ ha₁ (norm_nonneg _) (by positivity)
  have h2 : ‖a₂.1‖ * ‖ζ.1‖ ≤ A * (C * (2 * (n : ℝ) + 1) ^ K) :=
    mul_le_mul ha₂ hζ (norm_nonneg _) hA
  calc _ ≤ 10 * (C * (2 * (n : ℝ) + 1) ^ K * A + A * (C * (2 * (n : ℝ) + 1) ^ K)) := by
        linarith
    _ = _ := by ring

/-- One gap for the charge density gives one spatial decay rate for all words. -/
theorem spatial_decay_word (hT : T.Axioms)
    (hone : ∀ (R : ℝ) {w : List (L.carrier × YangMills.TestFunction)}, Cs w →
      T.translations.operator (spt R) (app T w T.fields.vacuum).1 = (app T (shw R w) T.fields.vacuum).1)
    {θ : L.carrier} (hc : WardCharge T θ) {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (hK : 1 ≤ K) (hgrow : ∀ n : ℕ,
      ‖(T.fields.field θ (win n) T.fields.vacuum).1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K ∧
      ‖(T.fields.field (T.adjointLabel θ) (win n) T.fields.vacuum).1‖ ≤
        C * (2 * (n : ℝ) + 1) ^ K) {b : ℝ} (hb : 0 < b)
    (hgap : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field θ f T.fields.vacuum).1 = 0)
    (hgap' : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0)
    {w : List (L.carrier × YangMills.TestFunction)} (hf : Cs w) :
    let u := (app T w T.fields.vacuum).1
    ∃ A : ℝ, ∀ R : ℝ,
      ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
        inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
          A * Real.exp (-(b / 32 * |R|)) := by
  intro u
  obtain ⟨r0, hr0⟩ := word_bound hf
  let r := max r0 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr : ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ‖z‖ ≤ r := fun a ha z hz =>
    (hr0 a ha z hz).trans (le_max_left _ _)
  obtain ⟨n0, hn0⟩ := exists_nat_ge (0 + 2 * r + 2)
  obtain ⟨B, hB, hsmall⟩ := change_small_word T hT hone hc hC hK hgrow hb hgap hgap' hr1 hf hr
  let G : ℝ → ℂ := fun R => inner ℂ u (T.translations.operator (spt R) u)
  have hadd : ∀ (x y : ℝ) (v : H.carrier), T.translations.operator (spt x)
      (T.translations.operator (spt y) v) = T.translations.operator (spt (x + y)) v := by
    intro x y v
    have := DFunLike.congr_fun (T.translations.add (spt x) (spt y)) v
    rw [ContinuousLinearMap.comp_apply] at this
    rw [this]
    congr 2
    ext i
    simp only [spt, PiLp.add_apply, PiLp.single_apply]
    split_ifs <;> simp
  have hpair : ∀ R s : ℝ, inner ℂ (app T (shw (-R) w) T.fields.vacuum).1
      (T.translations.operator (spt s) u) = G (s + R) := by
    intro R s
    rw [← hone _ hf, ← inner_of_norm _ (T.translations.unitary (spt R)), hadd, hadd,
      add_neg_cancel, add_comm R s]
    have : (spt 0 : Spacetime) = 0 := by simp [spt]
    rw [this, T.translations.identity]
    rfl
  have hder : ∀ R, ∃ d, HasDerivAt (fun s : ℝ =>
      inner ℂ (app T (shw (-R) w) T.fields.vacuum).1
        (T.translations.operator (spt s) u)) d 0 ∧ HasDerivAt G d R := by
    intro R
    have h1 := charge_word T hT hone hc (t := 0) (shw_cs hf (-R)) hf hr hn0 (by simp)
    refine ⟨_, h1, ?_⟩
    have h3 : HasDerivAt (fun s : ℝ => G (s + R)) _ 0 :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (hpair R s).symm)
    have h2 := HasDerivAt.comp_sub_const R R (f := fun s : ℝ => G (s + R)) (by rwa [sub_self])
    simpa only [sub_add_cancel] using h2
  choose G' hG0 hG using hder
  let c := b / 32
  have hc0 : 0 < c := by positivity
  let R0 := 16 * (r + 2)
  have hR0 : 0 ≤ R0 := by simp only [R0]; linarith
  let B' := B * ((32 * K / b) ^ K * Real.exp (b / 32 * (4 * r + 7)))
  have hB' : 0 ≤ B' := by positivity
  have hdec : ∀ R, R0 ≤ R → ‖G' R‖ ≤ B' * Real.exp (-(c * R)) := by
    intro R hR
    have hRp : 0 ≤ R := hR0.trans hR
    let n := ⌈R / 8 + 2 * r + 2⌉₊
    have h1 : R / 8 + 2 * r + 2 ≤ n := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ R / 8 + 2 * r + 3 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ R / 8 + 2 * r + 2 by positivity)
      simp only [n]
      linarith
    refine (hsmall R n _ (hG0 R) hR h1 h2).trans ?_
    let q := 2 * (n : ℝ) + 1
    have hq : 0 ≤ q := by positivity
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have h3 : q ≤ 32 * K / b * Real.exp (b / (32 * K) * q) := by
      have := Real.add_one_le_exp (b / (32 * K) * q)
      calc q = 32 * K / b * (b / (32 * K) * q) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have h4 : q ^ K ≤ (32 * K / b) ^ K * Real.exp (b / 32 * q) := by
      calc q ^ K ≤ (32 * K / b * Real.exp (b / (32 * K) * q)) ^ K := by gcongr
        _ = _ := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          field_simp
    have h5 : b / 32 * q + -(b * R / 16) ≤ b / 32 * (4 * r + 7) + -(c * R) := by
      have h6 : q ≤ R / 4 + (4 * r + 7) := by simp only [q]; linarith
      have h7 : b / 32 * q ≤ b / 32 * (R / 4 + (4 * r + 7)) := by gcongr
      have h8 : 0 ≤ b * R := by positivity
      simp only [c]
      nlinarith
    calc B * q ^ K * Real.exp (-(b * R / 16))
        ≤ B * ((32 * K / b) ^ K * Real.exp (b / 32 * q)) * Real.exp (-(b * R / 16)) := by gcongr
      _ = B * (32 * K / b) ^ K * Real.exp (b / 32 * q + -(b * R / 16)) := by
          rw [Real.exp_add]; ring
      _ ≤ B * (32 * K / b) ^ K * Real.exp (b / 32 * (4 * r + 7) + -(c * R)) := by gcongr
      _ = _ := by
          rw [Real.exp_add]; ring
  have hdiff : ∀ R S, R0 ≤ R → R ≤ S → ‖G S - G R‖ ≤ B' / c * Real.exp (-(c * R)) := by
    intro R S hR hRS
    have h2 : ∀ x : ℝ, HasDerivAt
        (fun x => B' / c * Real.exp (-(c * R)) - B' / c * Real.exp (-(c * x)))
        (B' * Real.exp (-(c * x))) x := by
      intro x
      have := ((((hasDerivAt_id x).const_mul c).neg.exp).const_mul (B' / c)).const_sub
        (B' / c * Real.exp (-(c * R)))
      refine this.congr_deriv ?_
      change -(B' / c * (Real.exp (-(c * x)) * -(c * 1))) = _
      field_simp
    have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun x => G x - G R) (f' := G') (a := R) (b := S)
      (B := fun x => B' / c * Real.exp (-(c * R)) - B' / c * Real.exp (-(c * x)))
      (fun x _ => ((hG x).sub_const _).continuousAt.continuousWithinAt)
      (fun x _ => ((hG x).sub_const _).hasDerivWithinAt)
      (by simp) h2
      (fun x hx => hdec x (hR.trans hx.1)) (right_mem_Icc.2 hRS)
    refine h3.trans ?_
    have : 0 ≤ B' / c * Real.exp (-(c * S)) := by positivity
    linarith
  have hexp : Tendsto (fun R : ℝ => B' / c * Real.exp (-(c * R))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => c * R) atTop atTop := tendsto_id.const_mul_atTop hc0
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (B' / c)
  have hcauchy : ∃ ℓ, Tendsto G atTop (𝓝 ℓ) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨R, hR1, hR2⟩ := ((hexp.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop R0)).exists
    exact ⟨R, fun S hS => by
      rw [dist_eq_norm]
      exact (hdiff R S hR2 hS).trans_lt hR1⟩
  obtain ⟨ℓ, hℓ⟩ := hcauchy
  have hval := limit_is_vacuum T hT u hℓ
  let v0 := inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u
  have hfar : ∀ R, R0 ≤ R → ‖G R - v0‖ ≤ B' / c * Real.exp (-(c * R)) := by
    intro R hR
    have h1 : Tendsto (fun S => ‖G S - G R‖) atTop (𝓝 ‖v0 - G R‖) := by
      rw [hval] at hℓ
      exact (hℓ.sub_const _).norm
    rw [norm_sub_rev]
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop R] with S hS
    exact hdiff R S hR hS
  have hbd : ∀ R, ‖G R - v0‖ ≤ ‖u‖ * ‖u‖ + ‖v0‖ := by
    intro R
    have := norm_inner_le_norm (𝕜 := ℂ) u (T.translations.operator (spt R) u)
    rw [T.translations.unitary] at this
    exact (norm_sub_le _ _).trans (add_le_add this le_rfl)
  let A := B' / c + (‖u‖ * ‖u‖ + ‖v0‖) * Real.exp (c * R0)
  have hpos : ∀ R, 0 ≤ R → ‖G R - v0‖ ≤ A * Real.exp (-(c * R)) := by
    intro R hR
    have hK : 0 ≤ ‖u‖ * ‖u‖ + ‖v0‖ := by positivity
    rcases le_total R0 R with h | h
    · refine (hfar R h).trans ?_
      gcongr
      simp only [A]
      have : 0 ≤ (‖u‖ * ‖u‖ + ‖v0‖) * Real.exp (c * R0) := by positivity
      linarith
    · have h1 : 1 ≤ Real.exp (c * R0) * Real.exp (-(c * R)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have := mul_le_mul_of_nonneg_left h hc0.le
        linarith
      calc _ ≤ (‖u‖ * ‖u‖ + ‖v0‖) * 1 := by rw [mul_one]; exact hbd R
        _ ≤ (‖u‖ * ‖u‖ + ‖v0‖) * (Real.exp (c * R0) * Real.exp (-(c * R))) := by gcongr
        _ ≤ _ := by
          simp only [A]
          have : 0 ≤ B' / c * Real.exp (-(c * R)) := by positivity
          linarith
  refine ⟨A, fun R => ?_⟩
  change ‖G R - v0‖ ≤ A * Real.exp (-(c * |R|))
  rcases le_total 0 R with h | h
  · rw [abs_of_nonneg h]
    exact hpos R h
  · rw [abs_of_nonpos h]
    have h1 : G R - v0 = (starRingEnd ℂ) (G (-R) - v0) := by
      have h2 : G R = (starRingEnd ℂ) (G (-R)) := by
        simp only [G]
        rw [inner_conj_symm, ← inner_of_norm _ (T.translations.unitary (spt R))
          (T.translations.operator (spt (-R)) u) u]
        congr 1
        have := DFunLike.congr_fun (T.translations.add (spt R) (spt (-R))) u
        rw [ContinuousLinearMap.comp_apply] at this
        rw [this]
        have e : spt R + spt (-R) = 0 := by
          ext i
          simp only [spt, PiLp.add_apply, PiLp.single_apply, PiLp.zero_apply]
          split_ifs <;> simp
        rw [e, T.translations.identity]
        rfl
      rw [map_sub, ← h2]
      simp only [v0, map_mul, inner_conj_symm]
      ring
    rw [h1, RCLike.norm_conj]
    exact hpos (-R) (by linarith)

/-- **One rate of spatial decay for all products of fields.** -/
theorem word_decay (hT : T.Axioms) (V : ℕ → Submodule ℂ L.carrier)
    (hV : ∀ n, FiniteDimensional ℂ (V n)) (hcov : ∀ l, ∃ n, l ∈ V n) {θ : L.carrier}
    (hc : WardCharge T θ) {b : ℝ} (hb : 0 < b)
    (hgap : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b} (T.fields.field θ f T.fields.vacuum).1 = 0)
    (hgap' : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b} (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0)
    {w : List (L.carrier × YangMills.TestFunction)} (hw : Cs w) :
    let u := (app T w T.fields.vacuum).1
    ∃ A : ℝ, ∀ R : ℝ,
      ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
        inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤ A * Real.exp (-(b / 32 * |R|)) := by
  have hnorm : ∀ {w : List (L.carrier × YangMills.TestFunction)}, Cs w → ∀ R : ℝ,
      ‖(app T (shw R w) T.fields.vacuum).1‖ = ‖(app T w T.fields.vacuum).1‖ := by
    intro w hw R
    have h1 := word_invariant T hT hc hb hgap hgap' hw hw R
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖(app T (shw R w) T.fields.vacuum).1‖ ^ 2 = ‖(app T w T.fields.vacuum).1‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hc1 : ∀ (l : L.carrier) {f : YangMills.TestFunction}, HasCompactSupport (f : Spacetime → ℂ) → Cs [(l, f)] := by
    intro l f hf a ha
    rw [List.mem_singleton.1 ha]
    exact hf
  have hone := labels_fixed T hT V hV hcov (fun l f R hf => hnorm (hc1 l hf) R)
    (fun l f hf => word_cont T hT hc (hc1 l hf) (hnorm (hc1 l hf)))
  obtain ⟨C, K, hC, hK, hgrow⟩ := win_growth2 T hT θ (T.adjointLabel θ)
  exact spatial_decay_word T hT (fun R w hw => word_shift T hT hone R hw) hc hC hK hgrow hb hgap hgap' hw

end Words

section Whole

open YMGap.SpatialDecayGap (no_low_energy)

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- Directional decay of one vector at one rate leaves it no low energy. -/
theorem gap_of_vector (hT : T.Axioms) {c : ℝ} (hc : 0 < c)
    (u : H.carrier) (hdec : ∀ {a b : ℝ}, 0 < b → b ^ 2 - a ^ 2 = 1 → ∃ A : ℝ, ∀ R : ℝ,
      ‖inner ℂ u (T.translations.operator (boostMap (-a) b (EuclideanSpace.single (0 : Axis) R)) u) -
        inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤ A * Real.exp (-(c * |R|)))
    {δ : ℝ} (hδ : δ < c / 4) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < δ} u = 0 := by
  let Ω := T.fields.vacuum.1
  let v := u - inner ℂ Ω u • Ω
  have hΩ : inner ℂ Ω Ω = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
    simp
  have hTΩ : ∀ x, T.translations.operator x Ω = Ω := fun x => by
    rw [← T.translationCompatibility]
    exact hT.w2.vacuumInvariant _
  have hΩT : ∀ x w, inner ℂ Ω (T.translations.operator x w) = inner ℂ Ω w := fun x w => by
    have := inner_of_norm _ (T.translations.unitary x) Ω w
    rwa [hTΩ] at this
  have hchar : ∀ x, charFun (T.energyMomentum.diagonal v) x =
      inner ℂ u (T.translations.operator x u) - inner ℂ u Ω * inner ℂ Ω u := by
    intro x
    rw [hT.w0.spectralRepresentation]
    simp only [v, map_sub, map_smul, hTΩ, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hΩT, hΩ, inner_conj_symm]
    ring
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  have hms : Measurable (fun p : Spacetime => p 0) := by fun_prop
  have hconeMeas : MeasurableSet forwardCone := by
    have : (forwardCone : Set Spacetime) = {x | ‖spatial x‖ ≤ time x} := rfl
    rw [this]
    refine measurableSet_le ?_ hmt
    refine Measurable.norm ?_
    unfold spatial
    fun_prop
  have hcone : ∀ᵐ p ∂(T.energyMomentum.diagonal v), |p 0| ≤ time p := by
    have h1 := T.energyMomentum.diagonalIdentity hconeMeas.compl v
    rw [hT.w0.positiveEnergy] at h1
    have h2 : (T.energyMomentum.diagonal v).real forwardConeᶜ = 0 := by
      have : ((T.energyMomentum.diagonal v).real forwardConeᶜ : ℂ) = 0 := by
        rw [h1]
        simp
      exact_mod_cast this
    have h3 : (T.energyMomentum.diagonal v) forwardConeᶜ = 0 :=
      (measureReal_eq_zero_iff).1 h2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with p hp
    exact cone_axis (not_not.1 hp)
  have hpos : ∀ a b : ℝ, 0 < b → b ^ 2 - a ^ 2 = 1 → ∃ A : ℝ, ∀ R : ℝ,
      ‖∫ p, Complex.exp (((R * (a * time p + b * p 0) : ℝ) : ℂ) * Complex.I)
        ∂(T.energyMomentum.diagonal v)‖ ≤ A * Real.exp (-(c * |R|)) := by
    intro a b hb h
    obtain ⟨A, hA⟩ := hdec (a := -a) hb (by linarith [neg_sq a])
    refine ⟨A, fun R => ?_⟩
    have h1 := hA R
    rw [← hchar, charFun_apply] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have h2 : inner ℝ p (boostMap (- -a) b (EuclideanSpace.single (0 : Axis) R)) =
        R * (a * time p + b * p 0) := by
      rw [PiLp.inner_apply, Fin.sum_univ_four, boost0, boost1, boost2, boost3]
      simp
      change _ = R * (a * p 3 + b * p 0)
      ring
    simp only [h2]
  have hmain := no_low_energy (ν := T.energyMomentum.diagonal v) hmt hms hcone hc (by
    intro a b h
    have hb0 : b ≠ 0 := by
      rintro rfl
      nlinarith [sq_nonneg a]
    rcases lt_or_gt_of_ne hb0 with hb | hb
    · obtain ⟨A, hA⟩ := hpos (-a) (-b) (by linarith) (by linarith [neg_sq a, neg_sq b])
      refine ⟨A, fun R hR => ?_⟩
      have h1 := hA (-R)
      rw [abs_neg, abs_of_nonneg hR] at h1
      refine le_of_eq_of_le ?_ h1
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have h2 : R * (a * time p + b * p 0) = -R * (-a * time p + -b * p 0) := by ring
      simp only [h2]
    · obtain ⟨A, hA⟩ := hpos a b hb h
      refine ⟨A, fun R hR => ?_⟩
      have h1 := hA R
      rwa [abs_of_nonneg hR] at h1)
  let S : Set Spacetime := {p | 0 < time p ∧ time p < δ}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  have hv : T.energyMomentum.projection S v = 0 := by
    refine projection_zero _ hS (measure_mono_null ?_ hmain)
    intro p hp
    exact hp.2.trans hδ
  have hΩ0 : T.energyMomentum.projection S Ω = 0 := by
    refine projection_zero _ hS ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS]
    have : (0 : Spacetime) ∉ S := fun h => lt_irrefl (0 : ℝ) h.1
    simp [this]
  have hu : u = v + inner ℂ Ω u • Ω := by simp [v]
  change T.energyMomentum.projection S u = 0
  rw [hu, map_add, map_smul, hv, hΩ0]
  simp

/-- A word moved by a symmetry, labels included. -/
def bw (g : T.poincare.Symmetry) (w : List (L.carrier × YangMills.TestFunction)) : List (L.carrier × YangMills.TestFunction) :=
  w.map fun a => (T.poincare.onLabels g a.1, T.poincare.onTests g a.2)

lemma bw_app (hT : T.Axioms) (g : T.poincare.Symmetry) (w : List (L.carrier × YangMills.TestFunction)) :
    T.poincare.onStates g (app T w T.fields.vacuum).1 = (app T (bw T g w) T.fields.vacuum).1 := by
  induction w with
  | nil => exact hT.w2.vacuumInvariant g
  | cons a w ih =>
    have h1 := hT.w2.fieldCovariance g a.1 a.2 (app T w T.fields.vacuum)
    have h2 : (⟨T.poincare.onStates g (app T w T.fields.vacuum).1,
        hT.w2.domainInvariant g (app T w T.fields.vacuum).2⟩ : T.fields.domain) = app T (bw T g w) T.fields.vacuum := Subtype.ext ih
    rw [h2] at h1
    exact h1

/-- One gap for all words with compact supports. -/
theorem word_gap (hT : T.Axioms) {c : ℝ} (hc : 0 < c)
    (hdec : ∀ {w : List (L.carrier × YangMills.TestFunction)}, Cs w →
      let u := (app T w T.fields.vacuum).1
      ∃ A : ℝ, ∀ R : ℝ, ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
        inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤ A * Real.exp (-(c * |R|)))
    {w : List (L.carrier × YangMills.TestFunction)} (hw : Cs w) {δ : ℝ} (hδ : δ < c / 4) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < δ} (app T w T.fields.vacuum).1 = 0 := by
  refine gap_of_vector T hT hc _ (fun {a b} hb h => ?_) hδ
  let g := bst T hb h
  have hg : (T.poincare.coordinates g).1.val.val = boostMap a b := by
    rw [show T.poincare.coordinates g = _ from bst_coord T hb h]; rfl
  have hcs : Cs (bw T g w) := fun d hd => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    exact bst_cs T hb h (hw e he)
  obtain ⟨A, hA⟩ := hdec hcs
  refine ⟨A, fun R => ?_⟩
  have h1 := hA R
  simp only [← bw_app T hT g w] at h1
  have hy : (T.poincare.coordinates g).1.val.val (boostMap (-a) b (EuclideanSpace.single (0 : Axis) R)) = EuclideanSpace.single (0 : Axis) R := by
    rw [hg]; exact boost_inv h _
  have hU := inner_of_norm _ (T.poincare.unitary g)
  have hvac := hT.w2.vacuumInvariant g
  have e1 := sym_inner T g (app T w T.fields.vacuum).1 (app T w T.fields.vacuum).1 (boostMap (-a) b (EuclideanSpace.single (0 : Axis) R))
  rw [hy] at e1
  have e2 := hU (app T w T.fields.vacuum).1 T.fields.vacuum.1
  have e3 := hU T.fields.vacuum.1 (app T w T.fields.vacuum).1
  rw [hvac] at e2 e3
  rwa [e1, e2, e3] at h1

lemma app_vec (w : List (L.carrier × YangMills.TestFunction)) : T.fields.vector w = app T w T.fields.vacuum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change T.fields.field a.1 a.2 (T.fields.vector w) = T.fields.field a.1 a.2 (app T w T.fields.vacuum)
    rw [ih]

lemma app_sub (p : List (L.carrier × YangMills.TestFunction)) (a b : T.fields.domain) :
    app T p (a - b) = app T p a - app T p b := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change T.fields.field c.1 c.2 (app T p (a - b)) = T.fields.field c.1 c.2 (app T p a) - T.fields.field c.1 c.2 (app T p b)
    rw [ih, map_sub]

/-- A product of fields depends continuously on each test. -/
lemma slot_lim (hT : T.Axioms) (p q : List (L.carrier × YangMills.TestFunction)) (l : L.carrier) {f : YangMills.TestFunction}
    {u : ℕ → YangMills.TestFunction} (hu : Tendsto u atTop (𝓝 f)) :
    Tendsto (fun j => (app T (p ++ (l, u j) :: q) T.fields.vacuum).1) atTop (𝓝 (app T (p ++ (l, f) :: q) T.fields.vacuum).1) := by
  -- the square of the norm is a vacuum expectation value
  let W : YangMills.TestFunction → List (L.carrier × YangMills.TestFunction) := fun d => p ++ (l, d) :: q
  let X : YangMills.TestFunction → List (L.carrier × YangMills.TestFunction) := fun d => adw T (W d) ++ W d
  let lab : List L.carrier := (X 0).map Prod.fst
  have hlab : ∀ d, (X d).map Prod.fst = lab := fun d => by simp [lab, X, W, adw, Function.comp_def]
  have hsq : ∀ d, ((‖(app T (W d) T.fields.vacuum).1‖ ^ 2 : ℝ) : ℂ) = inner ℂ T.fields.vacuum.1 (T.fields.vector (X d)).1 := fun d => by
    have e : app T (X d) T.fields.vacuum = app T (adw T (W d)) (app T (W d) T.fields.vacuum) := by
      change app T (adw T (W d) ++ W d) T.fields.vacuum = _
      generalize adw T (W d) = a, W d = c
      exact app_append T _ _ _
    rw [app_vec, e, ← adw_inner T hT (W d), inner_self_eq_norm_sq_to_K]; norm_cast
  have hdiff : ∀ d d', (app T (W (d - d')) T.fields.vacuum) = app T (W d) T.fields.vacuum - app T (W d') T.fields.vacuum := fun d d' => by
    simp only [W]
    rw [app_append, app_append, app_append, ← app_sub T p]
    congr 1
    change T.fields.field l (d - d') _ = T.fields.field l d _ - T.fields.field l d' _
    rw [map_sub, LinearMap.sub_apply]
  obtain ⟨C, j, hC, hb⟩ := YMGap.JointBound.vev_bound T hT (n := (X 0).length) fun i => ((X 0).get i).1
  let P := (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ)
  have hlen : ∀ d, (X d).length = (X 0).length := fun d => by simp [X, W, adw]
  let S : YangMills.TestFunction → List YangMills.TestFunction := fun d => (X d).map Prod.snd
  have hbd : ∀ d, ‖(app T (W d) T.fields.vacuum).1‖ ^ 2 ≤ C * ((S d).map P).prod := fun d => by
    have h1 : X d = List.ofFn fun i : Fin (X 0).length => (((X 0).get i).1, ((X d).get (Fin.cast (hlen d).symm i)).2) := by
      refine List.ext_get (by simp [hlen]) fun n h1 h2 => ?_
      have h3 : n < (X 0).length := by rw [← hlen d]; exact h1
      have h4 : ((X d).get ⟨n, h1⟩).1 = ((X 0).get ⟨n, h3⟩).1 := by
        have h5 := hlab d
        have h6 := congrArg (fun l => l[n]?) h5
        simp only [lab, List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h3, Option.map_some, Option.some.injEq] at h6
        exact h6
      refine Prod.ext ?_ ?_
      · simpa using h4
      · simp
    have h2 := hb fun i => ((X d).get (Fin.cast (hlen d).symm i)).2
    have h3 : T.fields.vacuumExpectation (fun i => ((X 0).get i).1) (fun i => ((X d).get (Fin.cast (hlen d).symm i)).2) =
        inner ℂ T.fields.vacuum.1 (T.fields.vector (X d)).1 := by
      unfold FieldSystem.vacuumExpectation
      rw [← h1]
    rw [h3, ← hsq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    have h4 : (S d).map P = List.ofFn fun i : Fin (X 0).length => P ((X d).get (Fin.cast (hlen d).symm i)).2 := by
      simp only [S]
      conv_lhs => rw [h1]
      rw [List.map_ofFn, List.map_ofFn]; rfl
    rw [h4, List.prod_ofFn]
  have hP0 : ∀ d, 0 ≤ P d := fun d => apply_nonneg _ _
  have hPc : Continuous P := by
    refine Seminorm.continuous_of_le (q := ∑ i ∈ Finset.Iic (j, j), schwartzSeminormFamily ℂ Spacetime ℂ i) ?_ (Seminorm.finset_sup_le_sum _ _)
    have e : (⇑(∑ i ∈ Finset.Iic (j, j), schwartzSeminormFamily ℂ Spacetime ℂ i) : YangMills.TestFunction → ℝ) =
        fun x => ∑ i ∈ Finset.Iic (j, j), schwartzSeminormFamily ℂ Spacetime ℂ i x := by
      ext x
      exact map_sum (⟨⟨fun q : Seminorm ℂ YangMills.TestFunction => q x, rfl⟩, fun _ _ => rfl⟩ : Seminorm ℂ YangMills.TestFunction →+ ℝ) _ _
    rw [e]
    exact continuous_finset_sum _ fun i _ => (schwartz_withSeminorms ℂ Spacetime ℂ).continuous_seminorm i
  have hcj : Continuous fun d : YangMills.TestFunction => conjugateTest d := conjugateTest.continuous
  have hprod : ∃ c : ℝ, ∀ d, ((S d).map P).prod = c * (P (conjugateTest d) * P d) := by
    refine ⟨(((adw T q).map fun a => P a.2).prod * ((adw T p).map fun a => P a.2).prod) * ((p.map fun a => P a.2).prod * (q.map fun a => P a.2).prod), fun d => ?_⟩
    simp only [S, X, W, adw, List.map_append, List.map_cons, List.reverse_append, List.reverse_cons, List.map_map, List.prod_append, List.prod_cons,
      List.map_nil, List.prod_nil, Function.comp_def, List.map_reverse]
    ring
  obtain ⟨c, hc⟩ := hprod
  have h0 : Tendsto (fun j => C * (c * (P (conjugateTest (u j - f)) * P (u j - f)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => u j - f) atTop (𝓝 0) := by simpa using hu.sub_const f
    have h2 : Continuous fun d => C * (c * (P (conjugateTest d) * P d)) := by fun_prop
    have h3 := (h2.tendsto 0).comp h1
    simpa [Function.comp_def] using h3
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun j => ‖(app T (W (u j)) T.fields.vacuum).1 - (app T (W f) T.fields.vacuum).1‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun j => ?_) h0
    have h2 := hbd (u j - f)
    rw [hdiff, hc] at h2
    exact h2
  have h2 := h1.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h2

/-- A band empty on all words with compact supports is empty. -/
theorem band_full (hT : T.Axioms) (P : H.Operator)
    (h : ∀ {w : List (L.carrier × YangMills.TestFunction)}, Cs w → P (app T w T.fields.vacuum).1 = 0) : P = 0 := by
  have h1 : ∀ p q : List (L.carrier × YangMills.TestFunction), Cs q → P (app T (p ++ q) T.fields.vacuum).1 = 0 := by
    intro p
    induction p using List.reverseRecOn with
    | nil => exact fun q hq => h hq
    | append_singleton p a ih =>
      intro q hq
      obtain ⟨u, hu, hlim⟩ := YMGap.DimGap.compact_support_dense a.2
      rw [List.append_assoc]
      have h2 := (P.continuous.tendsto _).comp (slot_lim T hT p q a.1 hlim)
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun j => ?_)
      refine (ih ((a.1, u j) :: q) fun c hc => ?_).symm
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hu j
      · exact hq c hc
  have h2 : ∀ x ∈ T.fields.domain, P x = 0 := fun x hx => by
    rw [hT.w1.domain.cyclicVacuum] at hx
    refine Submodule.span_induction (p := fun x _ => P x = 0) ?_ (map_zero P) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hx
    rintro _ ⟨w, rfl⟩
    change P (T.fields.vector w).1 = 0
    rw [app_vec]
    have := h1 w [] (by simp [Cs])
    rwa [List.append_nil] at this
  ext x
  exact congrFun (Continuous.ext_on hT.w1.domain.denseDomain P.continuous continuous_const fun x hx => h2 x hx) x

/-- **A gapped translation charge gives a gap on the whole Hilbert space.** -/
theorem full_gap (hT : T.Axioms) (V : ℕ → Submodule ℂ L.carrier)
    (hV : ∀ n, FiniteDimensional ℂ (V n)) (hcov : ∀ l, ∃ n, l ∈ V n) {θ : L.carrier}
    (hc : WardCharge T θ) {b : ℝ} (hb : 0 < b)
    (hgap : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b} (T.fields.field θ f T.fields.vacuum).1 = 0)
    (hgap' : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b} (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0)
    {δ : ℝ} (hδ : δ < b / 32 / 4) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < δ} = 0 :=
  band_full T hT _ fun hw => word_gap T hT (c := b / 32) (by positivity)
    (fun hw => word_decay T hT V hV hcov hc hb hgap hgap' hw) hw hδ

end Whole

end YMGap.FullGap

end

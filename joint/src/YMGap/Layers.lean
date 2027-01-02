import YMGap.Across

/-! # The spectrum of two layers

A box is cut into layers with a symmetric positive kernel `k` from one cut to the next. `k` itself may have negative eigenvalues. The kernel of two layers is a square, so it has none. So a box with an even number of layers is a sum of powers of nonnegative numbers (`squares`). -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Layers
open YMGap.Across

section Gen
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

lemma ci {f : Y → ℝ} (hf : Continuous f) : Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma ip [FirstCountableTopology X] [LocallyCompactSpace X] {F : X → Y → ℝ} (h : Continuous (Function.uncurry F)) : Continuous fun x => ∫ y, F x y ∂ν := by
  have := continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ
  simpa using this

lemma pos_int [Nonempty Y] [NeZero ν] {f : Y → ℝ} (hf : Continuous f) (h : ∀ y, 0 < f y) : 0 < ∫ y, f y ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (h y).le) (ci hf)]
  have : Function.support f = Set.univ := Set.eq_univ_of_forall fun y => (h y).ne'
  rw [this]
  exact (Measure.measure_univ_ne_zero.2 (NeZero.ne ν)).bot_lt
end Gen

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {k : SConfigG G S × SConfigG G S → ℝ}

lemma kcomp_cont {k l : SConfigG G S × SConfigG G S → ℝ} (hk : Continuous k) (hl : Continuous l) : Continuous (kcomp k l) := by
  refine ip (F := fun (p : SConfigG G S × SConfigG G S) V => k (p.1, V) * l (V, p.2)) ?_
  exact (hk.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul (hl.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))

lemma kit_cont (hk : Continuous k) : ∀ n, Continuous (kit k n)
  | 0 => hk
  | n + 1 => kcomp_cont hk (kit_cont hk n)

/-- The kernel along a path of cuts. -/
def path (k : SConfigG G S × SConfigG G S → ℝ) : (m : ℕ) → SConfigG G S → (Fin m → SConfigG G S) → SConfigG G S → ℝ
  | 0, a, _, b => k (a, b)
  | m + 1, a, w, b => k (a, w 0) * path k m (w 0) (Fin.tail w) b

lemma path_cont (hk : Continuous k) : ∀ m, Continuous fun q : SConfigG G S × (Fin m → SConfigG G S) × SConfigG G S => path k m q.1 q.2.1 q.2.2
  | 0 => hk.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  | m + 1 => by
    have h0 : Continuous fun q : SConfigG G S × (Fin (m + 1) → SConfigG G S) × SConfigG G S => q.2.1 0 := (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
    have ht : Continuous fun q : SConfigG G S × (Fin (m + 1) → SConfigG G S) × SConfigG G S => Fin.tail q.2.1 :=
      continuous_pi fun j => (continuous_apply j.succ).comp (continuous_fst.comp continuous_snd)
    exact (hk.comp (continuous_fst.prodMk h0)).mul ((path_cont hk m).comp (h0.prodMk (ht.prodMk (continuous_snd.comp continuous_snd))))

lemma path_int (hk : Continuous k) : ∀ (m : ℕ) (a b : SConfigG G S), ∫ w, path k m a w b ∂(Measure.pi fun _ : Fin m => sHaarG G (S := S)) = kit k m (a, b)
  | 0, a, b => by
    show ∫ _w, k (a, b) ∂(Measure.pi fun _ : Fin 0 => sHaarG G (S := S)) = k (a, b)
    simp
  | m + 1, a, b => by
    rw [integral_fin_cons]
    have c : Continuous fun p : SConfigG G S × (Fin m → SConfigG G S) => k (a, p.1) * path k m p.1 p.2 b :=
      (hk.comp (continuous_const.prodMk continuous_fst)).mul ((path_cont hk m).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    have e : ∀ p : SConfigG G S × (Fin m → SConfigG G S), path k (m + 1) a (Fin.cons p.1 p.2 : Fin (m + 1) → SConfigG G S) b = k (a, p.1) * path k m p.1 p.2 b := fun p => by
      simp only [path, Fin.cons_zero, Fin.tail_cons]
    simp only [e]
    rw [integral_prod _ (ci c)]
    show _ = ∫ V, k (a, V) * kit k m (V, b) ∂(sHaarG G (S := S))
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    show ∫ w, k (a, V) * path k m V w b ∂(Measure.pi fun _ : Fin m => sHaarG G (S := S)) = _
    rw [integral_const_mul, path_int hk m V b]

lemma path_open (k : SConfigG G S × SConfigG G S → ℝ) : ∀ (m : ℕ) (v : Fin (m + 1) → SConfigG G S) (b : SConfigG G S),
    (∏ i : Fin m, k (v i.castSucc, v i.succ)) * k (v (Fin.last m), b) = path k m (v 0) (Fin.tail v) b
  | 0, v, b => by rw [Fin.prod_univ_zero, one_mul]; rfl
  | m + 1, v, b => by
    have ih := path_open k m (Fin.tail v) b
    rw [Fin.prod_univ_succ, mul_assoc]
    show k (v 0, Fin.tail v 0) * _ = k (v 0, Fin.tail v 0) * path k m (Fin.tail v 0) (Fin.tail (Fin.tail v)) b
    rw [← ih]
    rfl

/-- **A closed box of layers is a trace.** -/
theorem cyclic (hk : Continuous k) (n : ℕ) :
    ∫ V, ∏ t : ZMod (n + 1), k (V t, V (t + 1)) ∂(Measure.pi fun _ : ZMod (n + 1) => sHaarG G (S := S)) = ∫ a, kit k n (a, a) ∂(sHaarG G (S := S)) := by
  have e : ∀ V : Fin (n + 1) → SConfigG G S, ∏ t : Fin (n + 1), k (V t, V (t + 1)) = path k n (V 0) (Fin.tail V) (V 0) := fun V => by
    rw [Fin.prod_univ_castSucc, ← path_open k n V (V 0), Fin.last_add_one]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [Fin.coeSucc_eq_succ]
  show ∫ V, ∏ t : Fin (n + 1), k (V t, V (t + 1)) ∂(Measure.pi fun _ : Fin (n + 1) => sHaarG G (S := S)) = _
  simp only [e]
  rw [integral_fin_cons]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have c : Continuous fun p : SConfigG G S × (Fin n → SConfigG G S) => path k n p.1 p.2 p.1 := (path_cont hk n).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst))
  rw [integral_prod _ (ci c)]
  exact integral_congr_ae (Eventually.of_forall fun a => path_int hk n a a)

lemma kcomp_assoc {k l r : SConfigG G S × SConfigG G S → ℝ} (hk : Continuous k) (hl : Continuous l) (hr : Continuous r) : kcomp (kcomp k l) r = kcomp k (kcomp l r) := by
  funext p
  show ∫ y, (∫ x, k (p.1, x) * l (x, y) ∂(sHaarG G (S := S))) * r (y, p.2) ∂(sHaarG G (S := S)) = ∫ x, k (p.1, x) * (∫ y, l (x, y) * r (y, p.2) ∂(sHaarG G (S := S))) ∂(sHaarG G (S := S))
  simp only [← integral_mul_const, ← integral_const_mul]
  have c : Continuous (Function.uncurry fun (y x : SConfigG G S) => k (p.1, x) * l (x, y) * r (y, p.2)) :=
    ((hk.comp (continuous_const.prodMk continuous_snd)).mul (hl.comp (continuous_snd.prodMk continuous_fst))).mul (hr.comp (continuous_fst.prodMk continuous_const))
  rw [integral_integral_swap (ci c)]
  simp only [mul_assoc]

lemma kit_two (hk : Continuous k) : ∀ n, kit (kit k 1) n = kit k (2 * n + 1)
  | 0 => rfl
  | n + 1 => by
    show kcomp (kcomp k k) (kit (kit k 1) n) = kcomp k (kcomp k (kit k (2 * n + 1)))
    rw [kit_two hk n, kcomp_assoc hk hk (kit_cont hk _)]

/-- The operator of a symmetric kernel is symmetric. -/
lemma sym_op (hk : Continuous k) {C : ℝ} (hC : ∀ p, |k p| ≤ C) (sy : ∀ x y, k (x, y) = k (y, x)) (f g : SliceHilbertG G S) :
    inner ℂ (kOp hk.measurable hC f) g = inner ℂ f (kOp hk.measurable hC g) := by
  have fi := integrable_slice f
  have gi := integrable_slice g
  have ke : Measurable fun p : SConfigG G S × SConfigG G S => (k p : ℂ) := Complex.measurable_ofReal.comp hk.measurable
  have cf : Integrable (fun V => conj (f V)) (sHaarG G (S := S)) := (RCLike.conjLIE (K := ℂ)).toLinearIsometry.toContinuousLinearMap.integrable_comp fi
  have J : Integrable (Function.uncurry fun x y : SConfigG G S => (k (x, y) : ℂ) * (g x * conj (f y))) ((sHaarG G (S := S)).prod (sHaarG G (S := S))) :=
    (gi.mul_prod cf).bdd_mul ke.aestronglyMeasurable (c := C) (Eventually.of_forall fun p => by rw [Complex.norm_real]; exact hC p)
  have a : inner ℂ (kOp hk.measurable hC f) g = ∫ x, ∫ y, (k (x, y) : ℂ) * (g x * conj (f y)) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kOp hk.measurable hC f] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, applyK]
    rw [← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [map_mul, Complex.conj_ofReal]; ring
  have b : inner ℂ f (kOp hk.measurable hC g) = ∫ y, ∫ x, (k (x, y) : ℂ) * (g x * conj (f y)) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kOp hk.measurable hC g] with y hy
    rw [hy]
    simp only [RCLike.inner_apply, applyK]
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [sy y x]; ring
  rw [a, b]
  exact integral_integral_swap J

/-- **The Two-Layer Theorem.** A box with an even number of layers, each with a symmetric, continuous and positive kernel, is a sum of powers of nonnegative numbers. -/
theorem squares (hk : Continuous k) (sy : ∀ x y, k (x, y) = k (y, x)) (kpos : ∀ p, 0 < k p) :
    ∃ (ι : Type) (μ : ι → ℝ) (j : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j) ∧ 0 < μ j ∧ ∀ m : ℕ, HasSum (fun i => μ i ^ (m + 2)) (∫ a, kit k (2 * m + 3) (a, a) ∂(sHaarG G (S := S))) := by
  have kc := kit_cont hk 1
  obtain ⟨C, hC⟩ := (isCompact_range hk).isBounded.exists_norm_le
  have hC' : ∀ p, |k p| ≤ C := fun p => hC _ ⟨p, rfl⟩
  have hD := kit_bdd hC' 1
  have pos : ∀ p, 0 < kit k 1 p := fun p =>
    pos_int ((hk.comp (continuous_const.prodMk continuous_id)).mul (hk.comp (continuous_id.prodMk continuous_const))) fun V => mul_pos (kpos _) (kpos _)
  obtain ⟨p0, -, hp0⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set (SConfigG G S × SConfigG G S))) ⟨(fun _ => 1, fun _ => 1), trivial⟩ kc.continuousOn
  have sy2 : ∀ x y, kit k 1 (x, y) = kit k 1 (y, x) := fun x y => by
    show ∫ V, k (x, V) * k (V, y) ∂(sHaarG G (S := S)) = ∫ V, k (y, V) * k (V, x) ∂(sHaarG G (S := S))
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only [sy x V, sy V y]; ring
  have sq : kOp kc.measurable hD = (kOp hk.measurable hC').comp (kOp hk.measurable hC') := by
    rw [kOp_comp]; exact kOp_congr rfl _ _ _ _
  have psd : (kOp kc.measurable hD).IsPositive := by
    refine ⟨fun f g => sym_op kc hD sy2 f g, fun f => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sq]
    show 0 ≤ RCLike.re (inner ℂ (kOp hk.measurable hC' (kOp hk.measurable hC' f)) f)
    rw [sym_op hk hC' sy]
    exact inner_self_nonneg
  obtain ⟨ι, μ, j, h0, h1, h2, h3⟩ := spectrum kc.measurable hD sy2 (cont_compact kc hD) psd (c := kit k 1 p0) (pos _) fun p => hp0 (Set.mem_univ p)
  refine ⟨ι, μ, j, h0, h1, h2, fun m => ?_⟩
  have := h3 m
  rwa [kit_two hk, show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at this

end YMGap.Layers
end
#print axioms YMGap.Layers.cyclic
#print axioms YMGap.Layers.squares

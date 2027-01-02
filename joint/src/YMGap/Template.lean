import YangMillsMassGap.R5_Wilson
import YMGap.Averages

/-! # One block rule for boxes of every shape

A block step replaces a fine lattice by a coarse one. The rule for one coarse link reads the field around it, lifted to the infinite lattice, and makes a choice among finitely many cases. Then it adds a little noise. Such a rule does not see the sides of the box. So the same rule works for a box with any four sides, and for the half box. Each step keeps the partition function exactly, and the blocked weight lies between two positive constants.

The block step in OpenAI's existence proof has this form. There it is written for four equal sides. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace YMGap.Template

variable {d : ℕ} {G : UGroup d}

/-- A field on the infinite lattice. -/
abbrev Cover (G : UGroup d) := (Fin 4 → ℤ) × Fin 4 → G.carrier

/-- The field of a box, seen from the site `x`, on the infinite lattice. -/
def lift {N : Fin 4 → ℕ} (x : QTorus N) (U : GaugeConfig G (QTorus N)) : Cover G := fun e => U ⟨fun μ => x μ + (e.1 μ : ZMod (N μ)), e.2⟩

/-- **A block rule.** `L` is the block side. At each coarse site a case in `A` is chosen with the probability `site`, and at each coarse link a case in `B` with the probability `bond`. Then `guess` is the coarse link before the noise. All read the field around the site on the infinite lattice. `price` sets the noise. -/
structure Rule (G : UGroup d) where
  L : ℕ
  pos : 0 < L
  A : Type
  B : Type
  finA : Fintype A
  finB : Fintype B
  site : Cover G → A → ℝ
  bond : Fin 4 → Cover G → A → A → B → ℝ
  guess : Fin 4 → Cover G → A → A → B → G.carrier
  price : G.carrier → ℝ
  site_meas : ∀ a, Measurable fun W => site W a
  bond_meas : ∀ μ a a' b, Measurable fun W => bond μ W a a' b
  guess_meas : ∀ μ a a' b, Measurable fun W => guess μ W a a' b
  price_cont : Continuous price
  site_nonneg : ∀ W a, 0 ≤ site W a
  bond_nonneg : ∀ μ W a a' b, 0 ≤ bond μ W a a' b
  site_sum : ∀ W, ∑ a, site W a = 1
  bond_sum : ∀ μ W a a', ∑ b, bond μ W a a' b = 1

/-- A weight between two positive constants. -/
structure Nice {N : Fin 4 → ℕ} (w : GaugeConfig G (QTorus N) → ℝ) : Prop where
  meas : Measurable w
  low : ∃ a : ℝ, 0 < a ∧ ∀ U, a ≤ w U
  high : ∃ b : ℝ, ∀ U, w U ≤ b

lemma lift_meas {N : Fin 4 → ℕ} (x : QTorus N) : Measurable fun U : GaugeConfig G (QTorus N) => lift x U :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- **The two boxes see the same field.** Let the sides `N` divide the sides `N'`, and repeat a field of the box `N` in the box `N'`. Then both boxes give the same field on the infinite lattice. So every rule makes the same choices with the same probabilities. -/
theorem same_view {N N' : Fin 4 → ℕ} (h : ∀ μ, N μ ∣ N' μ) (x : QTorus N') (U : GaugeConfig G (QTorus N)) :
    lift x (fun l : Link (QTorus N') => U ⟨fun μ => ZMod.castHom (h μ) (ZMod (N μ)) (l.site μ), l.dir⟩) = lift (fun μ => ZMod.castHom (h μ) (ZMod (N μ)) (x μ)) U := by
  funext e
  simp only [lift, map_add, map_intCast]

namespace Rule
variable (R : Rule G)

instance : Fintype R.A := R.finA
instance : Fintype R.B := R.finB
instance : NeZero R.L := ⟨R.pos.ne'⟩

/-- The fine sides. -/
abbrev fine (c : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ => c μ * R.L

instance fine_ne (c : Fin 4 → ℕ) [∀ μ, NeZero (c μ)] : ∀ μ, NeZero (R.fine c μ) := fun μ => ⟨Nat.mul_ne_zero (NeZero.ne (c μ)) R.pos.ne'⟩

/-- The corner of the block of a coarse site. -/
def corner {c : Fin 4 → ℕ} (x : QTorus c) : QTorus (R.fine c) := fun μ => (((x μ).val * R.L : ℕ) : ZMod (c μ * R.L))

variable {c : Fin 4 → ℕ} [∀ μ, NeZero (c μ)]

/-- **The neighbour's view.** The field seen from the next block in the direction `μ` is the field seen from this block, moved by one block side. So a rule for a link can use the frames of both its ends. -/
theorem next_view (x : QTorus c) (μ : Fin 4) (U : GaugeConfig G (QTorus (R.fine c))) (e : (Fin 4 → ℤ) × Fin 4) :
    lift (R.corner (Lattice4D.shift x μ)) U e = lift (R.corner x) U (e.1 + Pi.single μ (R.L : ℤ), e.2) := by
  have k : ∀ ν, R.corner (Lattice4D.shift x μ) ν = R.corner x ν + ((Pi.single μ (R.L : ℤ) : Fin 4 → ℤ) ν : ZMod (c ν * R.L)) := fun ν => by
    by_cases h : ν = μ
    · subst h
      have a : Lattice4D.shift x ν ν = x ν + 1 := by simp [shift_qtorus, qshift]
      have b : ((Lattice4D.shift x ν ν).val : ZMod (c ν)) = (((x ν).val + 1 : ℕ) : ZMod (c ν)) := by
        rw [ZMod.natCast_zmod_val, a]; push_cast; rw [ZMod.natCast_zmod_val]
      have m := ((ZMod.natCast_eq_natCast_iff _ _ _).1 b).mul_right' R.L
      have m' := (ZMod.natCast_eq_natCast_iff _ _ _).2 m
      simp only [corner, Pi.single_eq_same]
      rw [m']; push_cast; ring
    · have a : Lattice4D.shift x μ ν = x ν := by simp [shift_qtorus, qshift, h]
      simp [corner, a, Pi.single_eq_of_ne h]
  unfold lift
  congr 2
  funext ν
  rw [k ν]
  simp only [Pi.add_apply]
  push_cast
  ring

/-- The choices at all coarse sites and links. -/
abbrev Choices (c : Fin 4 → ℕ) := (QTorus c → R.A) × (Link (QTorus c) → R.B)

def chance (U : GaugeConfig G (QTorus (R.fine c))) (t : R.Choices c) : ℝ :=
  (∏ x, R.site (lift (R.corner x) U) (t.1 x)) * ∏ l : Link (QTorus c), R.bond l.dir (lift (R.corner l.site) U) (t.1 l.site) (t.1 (Lattice4D.shift l.site l.dir)) (t.2 l)

def coarse (U : GaugeConfig G (QTorus (R.fine c))) (t : R.Choices c) : GaugeConfig G (QTorus c) := fun l =>
  R.guess l.dir (lift (R.corner l.site) U) (t.1 l.site) (t.1 (Lattice4D.shift l.site l.dir)) (t.2 l)

def norm : ℝ := ∫ v : G.carrier, Real.exp (-R.price v) ∂(haarG G)

def noise (Q V : GaugeConfig G (QTorus c)) : ℝ := ∏ l, (R.norm)⁻¹ * Real.exp (-R.price (V l * (Q l)⁻¹))

/-- The probability density of the coarse field `V` for the fine field `U`. -/
def density (U : GaugeConfig G (QTorus (R.fine c))) (V : GaugeConfig G (QTorus c)) : ℝ := ∑ t : R.Choices c, R.chance U t * R.noise (R.coarse U t) V

/-- The blocked weight. -/
def push (w : GaugeConfig G (QTorus (R.fine c)) → ℝ) (V : GaugeConfig G (QTorus c)) : ℝ := ∫ U, R.density U V * w U ∂(haarConfigG G (Site := QTorus (R.fine c)))

lemma exp_cont : Continuous fun v : G.carrier => Real.exp (-R.price v) := Real.continuous_exp.comp R.price_cont.neg

lemma exp_int : Integrable (fun v : G.carrier => Real.exp (-R.price v)) (haarG G) := by
  obtain ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn R.exp_cont.continuousOn
  exact Integrable.of_bound R.exp_cont.aestronglyMeasurable C (Eventually.of_forall fun x => h x trivial)

lemma norm_pos : 0 < R.norm := integral_exp_pos R.exp_int

lemma chance_nonneg (U : GaugeConfig G (QTorus (R.fine c))) (t : R.Choices c) : 0 ≤ R.chance U t :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => R.site_nonneg _ _) (Finset.prod_nonneg fun _ _ => R.bond_nonneg _ _ _ _ _)

lemma chance_sum (U : GaugeConfig G (QTorus (R.fine c))) : ∑ t : R.Choices c, R.chance U t = 1 := by
  rw [Fintype.sum_prod_type]
  unfold chance
  have b : ∀ a : QTorus c → R.A, ∑ t : Link (QTorus c) → R.B, ∏ l : Link (QTorus c), R.bond l.dir (lift (R.corner l.site) U) (a l.site) (a (Lattice4D.shift l.site l.dir)) (t l) = 1 := fun a => by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun (l : Link (QTorus c)) b => R.bond l.dir (lift (R.corner l.site) U) (a l.site) (a (Lattice4D.shift l.site l.dir)) b]
    exact Finset.prod_eq_one fun l _ => R.bond_sum _ _ _ _
  simp only [← Finset.mul_sum, b, mul_one]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun (x : QTorus c) a => R.site (lift (R.corner x) U) a]
  exact Finset.prod_eq_one fun x _ => R.site_sum _

lemma noise_bounds : ∃ a b : ℝ, 0 < a ∧ ∀ Q V : GaugeConfig G (QTorus c), a ≤ R.noise Q V ∧ R.noise Q V ≤ b := by
  obtain ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn R.price_cont.continuousOn
  have h' : ∀ v, |R.price v| ≤ C := fun v => h v trivial
  have n0 := inv_pos.2 R.norm_pos
  refine ⟨∏ _l : Link (QTorus c), (R.norm)⁻¹ * Real.exp (-C), ∏ _l : Link (QTorus c), (R.norm)⁻¹ * Real.exp C, Finset.prod_pos fun _ _ => mul_pos n0 (Real.exp_pos _), fun Q V => ⟨?_, ?_⟩⟩
  · exact Finset.prod_le_prod (fun _ _ => (mul_pos n0 (Real.exp_pos _)).le) fun l _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(abs_le.1 (h' (V l * (Q l)⁻¹))).2])) n0.le
  · exact Finset.prod_le_prod (fun _ _ => (mul_pos n0 (Real.exp_pos _)).le) fun l _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(abs_le.1 (h' (V l * (Q l)⁻¹))).1])) n0.le

lemma density_bounds : ∃ a b : ℝ, 0 < a ∧ ∀ (U : GaugeConfig G (QTorus (R.fine c))) (V : GaugeConfig G (QTorus c)), a ≤ R.density U V ∧ R.density U V ≤ b := by
  obtain ⟨a, b, a0, h⟩ := R.noise_bounds (c := c)
  refine ⟨a, b, a0, fun U V => ⟨?_, ?_⟩⟩
  · calc a = ∑ t : R.Choices c, R.chance U t * a := by rw [← Finset.sum_mul, R.chance_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h _ _).1 (R.chance_nonneg U t)
  · calc _ ≤ ∑ t : R.Choices c, R.chance U t * b := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h _ _).2 (R.chance_nonneg U t)
      _ = b := by rw [← Finset.sum_mul, R.chance_sum, one_mul]

lemma coarse_meas (t : R.Choices c) : Measurable fun U : GaugeConfig G (QTorus (R.fine c)) => R.coarse U t :=
  measurable_pi_lambda _ fun _ => (R.guess_meas _ _ _ _).comp (lift_meas _)

lemma chance_meas (t : R.Choices c) : Measurable fun U : GaugeConfig G (QTorus (R.fine c)) => R.chance U t :=
  (Finset.measurable_fun_prod _ fun _ _ => (R.site_meas _).comp (lift_meas _)).mul (Finset.measurable_fun_prod _ fun _ _ => (R.bond_meas _ _ _ _).comp (lift_meas _))

lemma density_meas : Measurable fun p : GaugeConfig G (QTorus (R.fine c)) × GaugeConfig G (QTorus c) => R.density p.1 p.2 := by
  refine Finset.measurable_fun_sum _ fun t _ => ((R.chance_meas t).comp measurable_fst).mul (Finset.measurable_fun_prod _ fun l _ => measurable_const.mul (R.exp_cont.measurable.comp ?_))
  exact ((measurable_pi_apply l).comp measurable_snd).mul ((measurable_pi_apply l).comp ((R.coarse_meas t).comp measurable_fst)).inv

lemma noise_total (Q : GaugeConfig G (QTorus c)) : ∫ V, R.noise Q V ∂(haarConfigG G (Site := QTorus c)) = 1 := by
  unfold noise haarConfigG
  rw [integral_fintype_prod_eq_prod (fun (l : Link (QTorus c)) (v : G.carrier) => (R.norm)⁻¹ * Real.exp (-R.price (v * (Q l)⁻¹)))]
  refine Finset.prod_eq_one fun l _ => ?_
  have m : Measurable fun v : G.carrier => v * (Q l)⁻¹ := (continuous_mul_const _).measurable
  have e : ∫ v : G.carrier, Real.exp (-R.price (v * (Q l)⁻¹)) ∂(haarG G) = R.norm := by
    have k := integral_map (μ := haarG G) m.aemeasurable (f := fun v => Real.exp (-R.price v)) R.exp_cont.aestronglyMeasurable
    rw [haarSU2_map_mul_right] at k
    exact k.symm
  rw [integral_const_mul, e, inv_mul_cancel₀ R.norm_pos.ne']

lemma density_total (U : GaugeConfig G (QTorus (R.fine c))) : ∫ V, R.density U V ∂(haarConfigG G (Site := QTorus c)) = 1 := by
  obtain ⟨a, b, a0, h⟩ := R.noise_bounds (c := c)
  have i : ∀ t : R.Choices c, Integrable (fun V => R.chance U t * R.noise (R.coarse U t) V) (haarConfigG G (Site := QTorus c)) := fun t => by
    have m : Measurable fun V : GaugeConfig G (QTorus c) => R.noise (R.coarse U t) V :=
      Finset.measurable_fun_prod _ fun l _ => measurable_const.mul (R.exp_cont.measurable.comp ((measurable_pi_apply l).mul measurable_const))
    exact (Integrable.of_bound m.aestronglyMeasurable b (Eventually.of_forall fun V => by rw [Real.norm_of_nonneg (a0.le.trans (h _ _).1)]; exact (h _ _).2)).const_mul _
  unfold density
  rw [integral_finsetSum _ fun t _ => i t]
  simp only [integral_const_mul, R.noise_total, mul_one]
  exact R.chance_sum U

lemma joint_int {w : GaugeConfig G (QTorus (R.fine c)) → ℝ} (h : Nice w) :
    Integrable (fun p : GaugeConfig G (QTorus (R.fine c)) × GaugeConfig G (QTorus c) => R.density p.1 p.2 * w p.1) ((haarConfigG G (Site := QTorus (R.fine c))).prod (haarConfigG G (Site := QTorus c))) := by
  obtain ⟨a, b, a0, k⟩ := R.density_bounds (c := c)
  obtain ⟨a', a0', l⟩ := h.low
  obtain ⟨b', l'⟩ := h.high
  refine Integrable.of_bound (R.density_meas.mul (h.meas.comp measurable_fst)).aestronglyMeasurable (b * b') (Eventually.of_forall fun p => ?_)
  have p1 := k p.1 p.2
  rw [Real.norm_of_nonneg (mul_nonneg (a0.le.trans p1.1) (a0'.le.trans (l _)))]
  exact mul_le_mul p1.2 (l' _) (a0'.le.trans (l _)) (a0.le.trans (p1.1.trans p1.2))

/-- **A block step keeps the integral of the weight**, for every four sides. -/
theorem push_total {w : GaugeConfig G (QTorus (R.fine c)) → ℝ} (h : Nice w) :
    ∫ V, R.push w V ∂(haarConfigG G (Site := QTorus c)) = ∫ U, w U ∂(haarConfigG G (Site := QTorus (R.fine c))) := by
  unfold push
  rw [← integral_integral_swap (f := fun U V => R.density U V * w U) (R.joint_int h)]
  simp only [integral_mul_const, R.density_total, one_mul]

/-- The blocked weight lies between two positive constants again. -/
theorem push_nice {w : GaugeConfig G (QTorus (R.fine c)) → ℝ} (h : Nice w) : Nice (R.push w) := by
  obtain ⟨a, b, a0, k⟩ := R.density_bounds (c := c)
  obtain ⟨a', a0', l⟩ := h.low
  obtain ⟨b', l'⟩ := h.high
  have m : ∀ V : GaugeConfig G (QTorus c), Measurable fun U => R.density U V * w U := fun V => (R.density_meas.comp (measurable_id.prodMk measurable_const)).mul h.meas
  have lo : ∀ (V : GaugeConfig G (QTorus c)) U, a * a' ≤ R.density U V * w U := fun V U => mul_le_mul (k U V).1 (l U) a0'.le (a0.le.trans (k U V).1)
  have hi : ∀ (V : GaugeConfig G (QTorus c)) U, R.density U V * w U ≤ b * b' := fun V U => mul_le_mul (k U V).2 (l' U) (a0'.le.trans (l U)) (a0.le.trans ((k U V).1.trans (k U V).2))
  have i : ∀ V : GaugeConfig G (QTorus c), Integrable (fun U => R.density U V * w U) (haarConfigG G (Site := QTorus (R.fine c))) := fun V =>
    Integrable.of_bound (m V).aestronglyMeasurable (b * b') (Eventually.of_forall fun U => by rw [Real.norm_of_nonneg ((mul_pos a0 a0').le.trans (lo V U))]; exact hi V U)
  refine ⟨?_, ⟨a * a', mul_pos a0 a0', fun V => ?_⟩, ⟨b * b', fun V => ?_⟩⟩
  · have q : Measurable fun p : GaugeConfig G (QTorus c) × GaugeConfig G (QTorus (R.fine c)) => R.density p.2 p.1 * w p.2 := (R.density_meas.comp measurable_swap).mul (h.meas.comp measurable_snd)
    exact q.stronglyMeasurable.integral_prod_right.measurable
  · simpa [push] using integral_mono (integrable_const (a * a')) (i V) (lo V)
  · simpa [push] using integral_mono (i V) (integrable_const (b * b')) (hi V)

end Rule

lemma boltz_nice {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) : Nice fun U : GaugeConfig G (QTorus N) => boltz β U := by
  have c := continuous_boltz (G := G) (Site := QTorus N) β
  obtain ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_wilsonAction (G := G) (Site := QTorus N) β).continuousOn
  have h' : ∀ U : GaugeConfig G (QTorus N), |wilsonAction β U| ≤ C := fun U => h U trivial
  exact ⟨c.measurable, ⟨Real.exp (-C), Real.exp_pos _, fun U => Real.exp_le_exp.2 (by linarith [(abs_le.1 (h' U)).2])⟩, ⟨Real.exp C, fun U => Real.exp_le_exp.2 (by linarith [(abs_le.1 (h' U)).1])⟩⟩

/-- The total block side of a list of steps. -/
def sides (rs : List (Rule G)) : ℕ := (rs.map Rule.L).prod

/-- The Wilson weight after several block steps. The last rule in the list acts first. The sides `c` are those of the coarse box. -/
def blocked (β : ℝ) : (rs : List (Rule G)) → (c : Fin 4 → ℕ) → [∀ μ, NeZero (c μ)] → GaugeConfig G (QTorus c) → ℝ
  | [], _, _ => fun U => boltz β U
  | R :: rs, c, _ => R.push (blocked β rs (R.fine c))

theorem blocked_nice (β : ℝ) (rs : List (Rule G)) : ∀ (c : Fin 4 → ℕ) [∀ μ, NeZero (c μ)], Nice (blocked β rs c) := by
  induction rs with
  | nil => exact fun c _ => boltz_nice β
  | cons R rs ih => exact fun c _ => R.push_nice (ih (R.fine c))

/-- **The Template Theorem.** The same list of block rules, applied in a box with any four sides, gives a weight on the coarse box whose integral is the partition function of the fine box. -/
theorem blocked_total (β : ℝ) (rs : List (Rule G)) : ∀ (c : Fin 4 → ℕ) [∀ μ, NeZero (c μ)],
    ∫ V, blocked β rs c V ∂(haarConfigG G (Site := QTorus c)) = ZqG G β fun μ => c μ * sides rs := by
  induction rs with
  | nil =>
    intro c _
    have e : (fun μ => c μ * sides ([] : List (Rule G))) = c := funext fun μ => by simp [sides]
    rw [e, Zq_eq]; rfl
  | cons R rs ih =>
    intro c _
    have e : (fun μ => c μ * sides (R :: rs)) = fun μ => R.fine c μ * sides rs := funext fun μ => by simp [sides, Rule.fine, mul_assoc]
    rw [e, ← ih (R.fine c)]
    exact R.push_total (blocked_nice β rs (R.fine c))

/-- The effective action, with the sign of the exponent. -/
def action (β : ℝ) (rs : List (Rule G)) (c : Fin 4 → ℕ) [∀ μ, NeZero (c μ)] (V : GaugeConfig G (QTorus c)) : ℝ := Real.log (blocked β rs c V)

/-- Two meshes, blocked to one coarse box, give two weights as the Averages Theorem needs them. -/
theorem weights (β β' : ℝ) (rs rs' : List (Rule G)) (c : Fin 4 → ℕ) [∀ μ, NeZero (c μ)] :
    Averages.Weights (haarConfigG G (Site := QTorus c)) (action β rs c) (action β' rs' c) (ZqG G β fun μ => c μ * sides rs) (ZqG G β' fun μ => c μ * sides rs') := by
  have n := blocked_nice β rs c
  have n' := blocked_nice β' rs' c
  have ex : ∀ (b : ℝ) (r : List (Rule G)) V, Real.exp (action b r c V) = blocked b r c V := fun b r V => by
    obtain ⟨a, a0, h⟩ := (blocked_nice b r c).low
    exact Real.exp_log (a0.trans_le (h V))
  have bd : ∀ (b : ℝ) (r : List (Rule G)), ∃ C, ∀ V, |action b r c V| ≤ C := fun b r => by
    obtain ⟨a, a0, h⟩ := (blocked_nice b r c).low
    obtain ⟨u, h'⟩ := (blocked_nice b r c).high
    refine ⟨max (-Real.log a) (Real.log u), fun V => abs_le.2 ⟨?_, (Real.log_le_log (a0.trans_le (h V)) (h' V)).trans (le_max_right _ _)⟩⟩
    have p := Real.log_le_log a0 (h V)
    have q := le_max_left (-Real.log a) (Real.log u)
    show -_ ≤ Real.log _
    linarith
  have ms : ∀ (b : ℝ) (r : List (Rule G)), Measurable (action b r c) := fun b r => Real.measurable_log.comp (blocked_nice b r c).meas
  have i0 : ∀ (b : ℝ) (r : List (Rule G)), Integrable (fun V => Real.exp (action b r c V)) (haarConfigG G (Site := QTorus c)) := fun b r => by
    obtain ⟨C, h⟩ := bd b r
    exact Integrable.of_bound (Real.measurable_exp.comp (ms b r)).aestronglyMeasurable (Real.exp C) (Eventually.of_forall fun V => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (abs_le.1 (h V)).2)
  have i1 : ∀ (b b' : ℝ) (r r' : List (Rule G)), Integrable (fun V => (action b' r' c V - action b r c V) * Real.exp (action b r c V)) (haarConfigG G (Site := QTorus c)) := fun b b' r r' => by
    obtain ⟨C, h⟩ := bd b r
    obtain ⟨C', h'⟩ := bd b' r'
    exact (i0 b r).bdd_mul ((ms b' r').sub (ms b r)).aestronglyMeasurable (c := C' + C) (Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add (h' V) (h V)))
  refine ⟨IsProbabilityMeasure.ne_zero _, i0 β rs, i0 β' rs', i1 β β' rs rs', i1 β' β rs' rs, ?_, ?_⟩
  · simp only [ex]; exact (blocked_total β rs c).symm
  · simp only [ex]; exact (blocked_total β' rs' c).symm

/-- An example of a rule: the coarse link is the product of the fine links along it, up to noise. -/
def straight (G : UGroup d) (L : ℕ) (hL : 0 < L) (price : G.carrier → ℝ) (hp : Continuous price) : Rule G where
  L := L
  pos := hL
  A := Unit
  B := Unit
  finA := inferInstance
  finB := inferInstance
  site := fun _ _ => 1
  bond := fun _ _ _ _ _ => 1
  guess := fun μ W _ _ _ => ((List.range L).map fun (i : ℕ) => W ((Pi.single μ (i : ℤ) : Fin 4 → ℤ), μ)).prod
  price := price
  site_meas := fun _ => measurable_const
  bond_meas := fun _ _ _ _ => measurable_const
  guess_meas := fun μ _ _ _ => (continuous_list_prod (List.range L) fun (i : ℕ) _ => continuous_apply ((Pi.single μ (i : ℤ) : Fin 4 → ℤ), μ)).measurable
  price_cont := hp
  site_nonneg := fun _ _ => zero_le_one
  bond_nonneg := fun _ _ _ _ _ => zero_le_one
  site_sum := fun _ => by simp
  bond_sum := fun _ _ _ _ => by simp

end YMGap.Template
end
#print axioms YMGap.Template.same_view
#print axioms YMGap.Template.Rule.next_view
#print axioms YMGap.Template.blocked_total
#print axioms YMGap.Template.weights
#print axioms YMGap.Template.straight

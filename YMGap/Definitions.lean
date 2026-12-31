import Mathlib
namespace OpenAI

-- ===== OpenAI Geometry.lean, text unchanged
section

/-! Compact matrix gauge groups and separated configurations in four dimensions. -/
set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Set Function TopologicalSpace
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius

/-! ## Compact simple matrix gauge groups -/

/-- The fixed faithful unitary representation used to describe a gauge
group. -/
abbrev UnitaryRepresentation (n : ℕ) := Matrix.unitaryGroup (Fin (n + 1)) ℂ

/-- A compact matrix gauge group together with its one-parameter Lie
algebra.  The last field prevents the Lie algebra from being arbitrary: it
consists exactly of the matrices whose exponentials stay in the group. -/
structure GaugeGroup where
  n : ℕ
  image : Subgroup (UnitaryRepresentation n)
  imageClosed : IsClosed (image : Set (UnitaryRepresentation n))
  lieAlgebra : Submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  generates : ∀ X,
    X ∈ lieAlgebra ↔
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈
        Set.range (fun u : image ↦ (u.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))

namespace GaugeGroup

/-- Real simplicity of the Lie algebra, including the nonabelian
condition. -/
def IsSimple (gauge : GaugeGroup) : Prop :=
  (∃ X ∈ gauge.lieAlgebra, ∃ Y ∈ gauge.lieAlgebra,
    X * Y - Y * X ≠ 0) ∧
  ∀ ideal : Submodule ℝ (Matrix (Fin (gauge.n + 1)) (Fin (gauge.n + 1)) ℂ),
    ideal ≤ gauge.lieAlgebra →
    (∀ X ∈ gauge.lieAlgebra, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) →
    ideal = ⊥ ∨ ideal = gauge.lieAlgebra

end GaugeGroup

/-! ## Spacetime and test functions -/

abbrev Axis := Fin 4
abbrev SpaceAxis := Fin 3
abbrev timeAxis : Axis := Fin.last 3
abbrev Spacetime := EuclideanSpace ℝ Axis
abbrev Space := EuclideanSpace ℝ SpaceAxis

abbrev Points (n : ℕ) := PiLp 2 (fun _ : Fin n => Spacetime)

def separated (n : ℕ) : Opens (Points n) :=
  ⟨{x | Function.Injective x.ofLp}, by
    classical
    have eqSet : {x : Points n | Function.Injective x.ofLp} =
        ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {x : Points n | x i ≠ x j} := by
      ext x
      simp only [mem_setOf_eq, mem_iInter]
      exact ⟨fun h i j hij => fun he => hij (h he), fun h i j he => by_contra fun hij => h i j hij he⟩
    rw [eqSet]
    apply isOpen_iInter_of_finite; intro i
    apply isOpen_iInter_of_finite; intro j
    apply isOpen_iInter_of_finite; intro _
    exact isOpen_ne_fun (PiLp.continuous_apply _ _ i) (PiLp.continuous_apply _ _ j)⟩

abbrev SeparatedTest (n : ℕ) := _root_.TestFunction (separated n) ℂ ⊤

end YangMills
end
end

-- ===== OpenAI FreeFields.lean, text unchanged
section

/-! Gauge-invariant local polynomials in the free curvature and the Wick moments that determine their correlations. -/
set_option autoImplicit false
noncomputable section
namespace YangMills.Maxwell
open Function Set
open scoped BigOperators Topology InnerProductSpace Classical

abbrev Color (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Tensor (m j : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin j => Spacetime) (Color m)
abbrev TwoJet (m j : ℕ) := Axis → Axis → Tensor m j

def partialD {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Axis) (f : Spacetime → V) (x : Spacetime) := fderiv ℝ f x (EuclideanSpace.single a 1)

def diagonal {m j : ℕ} (A : Tensor m j) (x : Spacetime) := A (fun _ => x)

/-- Ordinary curvature derivatives commute. The two form indices are antisymmetric,
and the Taylor two-form is closed and divergence-free. -/
def OnShell {m j : ℕ} (A : TwoJet m j) : Prop :=
  (∀ a b v (σ : Equiv.Perm (Fin j)), A a b (v ∘ σ) = A a b v) ∧
  (∀ a b, A a b = - A b a) ∧
  (∀ a b c x, partialD a (diagonal (A b c)) x + partialD b (diagonal (A c a)) x +
    partialD c (diagonal (A a b)) x = 0) ∧
  ∀ b x, ∑ a, partialD a (diagonal (A a b)) x = 0

/-- Coordinates on the specified shell, in a trace-normalized color frame. -/
structure Coordinates (g : GaugeGroup) where
  m : ℕ
  matrix : Color m →ₗ[ℝ] Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ
  colors : LinearMap.range matrix = g.lieAlgebra
  traceForm (c e : Color m) : -(matrix c * matrix e).trace.re =
    ((g.n+1 : ℕ) : ℝ) * inner ℝ c e
  shell (j : ℕ) : Submodule ℝ (TwoJet m j)
  shell_iff (j) (A : TwoJet m j) : A ∈ shell j ↔ OnShell A
  rank : ℕ → ℕ
  basis (j : ℕ) : Module.Basis (Fin (rank j)) ℝ (shell j)
  rotate (u : g.image) (j : ℕ) : shell j →ₗ[ℝ] shell j
  adjoint (u : g.image) (j) (A : shell j) (a b v) :
    matrix ((rotate u j A).val a b v) = u.val.val * matrix (A.val a b v) * star u.val.val

namespace Coordinates
variable {g : GaugeGroup} (B : Coordinates g)
abbrev Key := (j : ℕ) × Fin (B.rank j)
abbrev Pol := MvPolynomial B.Key ℂ
abbrev Tower := (j : ℕ) → B.shell j

def eval (A : B.Tower) : B.Pol →ₐ[ℂ] ℂ := MvPolynomial.aeval
  fun i => ((B.basis i.1).repr (A i.1) i.2 : ℝ)

/-- The total monomial weight counts each order-j curvature factor with weight j+2. -/
def Admissible (d : ℕ) (p : B.Pol) : Prop :=
  p ∈ MvPolynomial.restrictSupport ℂ {s | Finsupp.weight (fun i : B.Key => i.1+2) s ≤ d} ∧
  ∀ u : g.image, ∀ A : B.Tower, B.eval (fun j => B.rotate u j (A j)) p = B.eval A p

def green (x : Spacetime) : ℝ := (4 * Real.pi^2)⁻¹ * (‖x‖^2)⁻¹
def rightCurl (b k l : Axis) : Spacetime → ℝ :=
  (if k=b then partialD l green else 0) - (if l=b then partialD k green else 0)
def curvatureKernel (a b k l : Axis) :=
  partialD a (rightCurl b k l) - partialD b (rightCurl a k l)

def taylor {m : ℕ} (f : Axis → Axis → Spacetime → Color m) (j : ℕ) (x : Spacetime) :
    TwoJet m j := fun a b => (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (f a b) x

/-- Pair two coordinate probes against the differentiated double curl of the
massless propagator. The sign accounts for derivatives at the second insertion. -/
def covariance (p q : B.Key) (x y : Spacetime) : ℂ :=
  let project (j : ℕ) : TwoJet B.m j →ₗ[ℝ] B.shell j := @LinearMap.leftInverse ℝ (B.shell j) (TwoJet B.m j) _ _ _ _ _ (B.shell j).subtype
  let leg (i : B.Key) : TwoJet B.m i.1 →ₗ[ℝ] ℝ := ((B.basis i.1).coord i.2).comp (project i.1)
  let e (c : Fin B.m) : Color B.m := EuclideanSpace.single c 1
  let response (k l : Axis) (z : Spacetime) : Color B.m :=
    ∑ c, leg p (taylor (fun a b w => curvatureKernel a b k l w • e c) p.1 z) • e c
  (((-1 : ℝ)^q.1 * leg q (taylor response q.1 (x-y))) : ℝ)

abbrev Occ {n : ℕ} (W : Fin n → B.Key →₀ ℕ) :=
  {p : Fin n × B.Key × ℕ // p.2.2 < W p.1 p.2.1}
abbrev Pairing {n : ℕ} (W : Fin n → B.Key →₀ ℕ) :=
  {s : Equiv.Perm (B.Occ W) // s*s = 1 ∧ ∀ v, (s v).val.1 ≠ v.val.1}

/-- All complete cross-insertion pairings, with each edge counted once. Both
index sets are finite because each monomial has finite support. -/
def wickMonomial {n : ℕ} (x : Points n) (W : Fin n → B.Key →₀ ℕ) : ℂ :=
  ∑ᶠ s : B.Pairing W, ∏ᶠ v : B.Occ W,
    if v.val.1 < (s.val v).val.1 then
      B.covariance v.val.2.1 (s.val v).val.2.1 (x v.val.1) (x (s.val v).val.1)
    else 1

/-- The Euclidean stress tensor with its translation Ward normalization. -/
def stressValue (A : B.Tower) (a b : Axis) : ℂ :=
  let F (i j : Axis) := (A 0).val i j (fun _ => 0)
  let energy (i j : Axis) : ℝ := ∑ l, inner ℝ (F i l) (F j l)
  let trace : ℝ := ∑ i, energy i i
  show ℂ from -(↑(energy a b - (if a = b then 1 else 0 : ℝ) * (1/4) * trace) : ℂ)

end Coordinates

structure Reference (g : GaugeGroup) extends Coordinates g where
  sector (d : ℕ) : Submodule ℂ toCoordinates.Pol
  sector_iff (d p) : p ∈ sector d ↔ toCoordinates.Admissible d p
  moment {n : ℕ} (x : Points n) : MultilinearMap ℂ (fun _ : Fin n => toCoordinates.Pol) ℂ
  wick {n : ℕ} (x : Points n) (W : Fin n → toCoordinates.Key →₀ ℕ) :
    moment x (fun i => MvPolynomial.basisMonomials _ ℂ (W i)) = toCoordinates.wickMonomial x W
  stress (a b : Axis) : sector 4
  stress_eval (A : toCoordinates.Tower) (a b) :
    toCoordinates.eval A (stress a b).val = toCoordinates.stressValue A a b
  detected (d) (p : sector d) :
    (∀ n (w : Fin n → Σ e, sector e) (x : Points (n+1)), x ∈ YangMills.separated _ →
      moment x (Fin.cons p.val (fun i => (w i).2.val)) = 0) ↔ p = 0

end YangMills.Maxwell
end
end

-- ===== OpenAI Wightman.lean, text unchanged
section

/-! Smeared quantum fields, spacetime symmetry and the Wightman axioms. -/
set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set Function
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius

def time (x : Spacetime) : ℝ := x timeAxis

def spatial (x : Spacetime) : Space :=
  WithLp.toLp 2 fun i ↦ x i.castSucc

/-- The closed forward light cone in the convention where time is the final
coordinate. -/
def forwardCone : Set Spacetime := {x | ‖spatial x‖ ≤ time x}

def minkowskiSquare (x : Spacetime) : ℝ := time x ^ 2 - ‖spatial x‖ ^ 2

def spacelike : Set Spacetime := {x | minkowskiSquare x < 0}

abbrev TestFunction := SchwartzMap Spacetime ℂ

/-- Pointwise complex conjugation of a Schwartz test function. -/
def conjugateTest : TestFunction →L[ℝ] TestFunction :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-! ## Basic quantum-field structures -/

/-- A bundled complex Hilbert space. -/
structure HilbertSpace where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]

attribute [instance] HilbertSpace.normedAddCommGroup
attribute [instance] HilbertSpace.innerProductSpace
attribute [instance] HilbertSpace.completeSpace

namespace HilbertSpace

abbrev Operator (H : HilbertSpace) := H.carrier →L[ℂ] H.carrier

end HilbertSpace

/-- A bundled complex vector space of field labels. -/
structure FieldLabels where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]

attribute [instance] FieldLabels.addCommGroup
attribute [instance] FieldLabels.module

/-- Operator-valued tempered fields on one common invariant domain. -/
structure FieldSystem (H : HilbertSpace) (Labels : FieldLabels) where
  domain : Submodule ℂ H.carrier
  vacuum : domain
  field : Labels.carrier →ₗ[ℂ]
    TestFunction →ₗ[ℂ] (domain →ₗ[ℂ] domain)

namespace FieldSystem

variable {H : HilbertSpace} {Labels : FieldLabels}

def vector (fields : FieldSystem H Labels) :
    List (Labels.carrier × TestFunction) → fields.domain
  | [] => fields.vacuum
  | letter :: word => fields.field letter.1 letter.2 (fields.vector word)

/-- The vacuum expectation of an ordered product of smeared fields. -/
def vacuumExpectation (fields : FieldSystem H Labels) {n : ℕ}
    (labels : Fin n → Labels.carrier) (tests : Fin n → TestFunction) : ℂ :=
  inner ℂ fields.vacuum.1
    (fields.vector (List.ofFn fun i ↦ (labels i, tests i))).1

/-- W1's common-domain, temperedness, and cyclic-vacuum requirements. -/
structure DomainAxioms (fields : FieldSystem H Labels) : Prop where
  normalizedVacuum : ‖fields.vacuum.1‖ = 1
  denseDomain : Dense (fields.domain : Set H.carrier)
  cyclicVacuum : fields.domain =
    Submodule.span ℂ (Set.range fun word ↦ (fields.vector word).1)
  tempered (label : Labels.carrier) (state : fields.domain) :
    Continuous fun test ↦ (fields.field label test state).1

/-- The smeared adjoint identity on the common domain. -/
def AdjointAxiom (fields : FieldSystem H Labels)
    (adjointLabel : Labels.carrier →ₛₗ[starRingEnd ℂ] Labels.carrier) : Prop :=
  ∀ label test (left right : fields.domain),
    inner ℂ (fields.field label test left).1 right.1 =
      inner ℂ left.1
        (fields.field (adjointLabel label) (conjugateTest test) right).1

/-- Two test functions are causally disjoint when every difference of
points in their supports is spacelike. -/
def SpacelikeSeparated (left right : TestFunction) : Prop :=
  ∀ x ∈ tsupport left, ∀ y ∈ tsupport right, x - y ∈ spacelike

/-- W3's local commutativity condition. -/
def LocalCommutativity (fields : FieldSystem H Labels) : Prop :=
  ∀ leftLabel rightLabel leftTest rightTest,
    SpacelikeSeparated leftTest rightTest →
    ∀ state : fields.domain,
      fields.field leftLabel leftTest
          (fields.field rightLabel rightTest state) =
        fields.field rightLabel rightTest
          (fields.field leftLabel leftTest state)

/-- Each nonzero label has a nonzero smeared field operator. -/
def Faithful (fields : FieldSystem H Labels) : Prop :=
  ∀ label : Labels.carrier, label ≠ 0 →
    ∃ test : TestFunction, fields.field label test ≠ 0

end FieldSystem

/-! ## Translations, spectrum, and Poincaré covariance -/

/-- A strongly continuous unitary representation of spacetime
translations. -/
structure TranslationAction (H : HilbertSpace) where
  operator : Spacetime → H.Operator
  identity : operator 0 = ContinuousLinearMap.id ℂ _
  add (x y : Spacetime) :
    (operator x).comp (operator y) = operator (x + y)
  unitary (x : Spacetime) (state : H.carrier) :
    ‖operator x state‖ = ‖state‖
  stronglyContinuous (state : H.carrier) :
    Continuous fun x ↦ operator x state

/-- A projection-valued joint energy–momentum measure. -/
structure EnergyMomentumMeasure (H : HilbertSpace) where
  projection : Set Spacetime → H.Operator
  empty : projection ∅ = 0
  univ : projection Set.univ = ContinuousLinearMap.id ℂ _
  intersection {left right : Set Spacetime} :
    MeasurableSet left → MeasurableSet right →
      (projection left).comp (projection right) = projection (left ∩ right)
  selfAdjoint {region : Set Spacetime} :
    MeasurableSet region →
      (projection region).adjoint = projection region
  countablyAdditive (regions : ℕ → Set Spacetime)
      (measurable : ∀ i, MeasurableSet (regions i))
      (disjoint : Pairwise (Disjoint on regions)) (state : H.carrier) :
    HasSum (fun i ↦ projection (regions i) state)
      (projection (⋃ i, regions i) state)
  diagonal : H.carrier → Measure Spacetime
  finite (state : H.carrier) : IsFiniteMeasure (diagonal state)
  diagonalIdentity {region : Set Spacetime} (measurable : MeasurableSet region)
      (state : H.carrier) :
    ↑((diagonal state).real region) =
      inner ℂ state (projection region state)

namespace EnergyMomentumMeasure

attribute [instance] finite

end EnergyMomentumMeasure

/-- Proper, time-orientation-preserving linear transformations of Minkowski space. -/
abbrev ProperLorentz := {g : (Spacetime →L[ℝ] Spacetime)ˣ //
  LinearMap.det g.val.toLinearMap = 1 ∧
  (∀ x, minkowskiSquare (g.val x) = minkowskiSquare x) ∧
  (∀ x, g.val x ∈ forwardCone ↔ x ∈ forwardCone)}

/-- Standard coordinates on the full proper orthochronous Poincaré group. -/
abbrev PoincareCoordinates := ProperLorentz × Spacetime

/-- An action in any homeomorphic coordinate system, with its group law and
pullback of tests fixed by the ordinary affine action on spacetime. -/
structure PoincareAction (H : HilbertSpace) (Labels : FieldLabels) where
  Symmetry : Type
  [one : One Symmetry]
  [mul : Mul Symmetry]
  [topology : TopologicalSpace Symmetry]
  onStates : Symmetry → H.Operator
  onLabels : Symmetry → Labels.carrier ≃ₗ[ℂ] Labels.carrier
  onTests : Symmetry → TestFunction → TestFunction
  pureTranslation : Spacetime → Symmetry
  identity : onStates 1 = ContinuousLinearMap.id ℂ _
  composition (g h : Symmetry) :
    onStates (g * h) = (onStates g).comp (onStates h)
  unitary (g : Symmetry) (state : H.carrier) :
    ‖onStates g state‖ = ‖state‖
  stronglyContinuous (state : H.carrier) :
    Continuous fun g ↦ onStates g state
  coordinates : Symmetry ≃ₜ PoincareCoordinates
  identityCoordinates : (coordinates 1).1.val = 1 ∧ (coordinates 1).2 = 0
  productCoordinates (g h : Symmetry) :
    (coordinates (g * h)).1.val = (coordinates g).1.val * (coordinates h).1.val ∧
    (coordinates (g * h)).2 = (coordinates g).1.val.val (coordinates h).2 + (coordinates g).2
  translationCoordinates (x : Spacetime) :
    (coordinates (pureTranslation x)).1.val = 1 ∧ (coordinates (pureTranslation x)).2 = x
  pullback (g : Symmetry) (f : TestFunction) (x : Spacetime) :
    onTests g f x = f (((coordinates g).1.val⁻¹).val (x - (coordinates g).2))
  translationZero : pureTranslation 0 = 1
  translationAdd (x y : Spacetime) :
    pureTranslation (x + y) = pureTranslation x * pureTranslation y

attribute [instance] PoincareAction.one
attribute [instance] PoincareAction.mul
attribute [instance] PoincareAction.topology

/-! ## Wightman axioms W0–W3 -/

/-- The observable data of a relativistic quantum field theory. -/
structure WightmanTheory (H : HilbertSpace) (Labels : FieldLabels) where
  fields : FieldSystem H Labels
  adjointLabel : Labels.carrier →ₛₗ[starRingEnd ℂ] Labels.carrier
  translations : TranslationAction H
  energyMomentum : EnergyMomentumMeasure H
  poincare : PoincareAction H Labels
  translationCompatibility (x : Spacetime) :
    poincare.onStates (poincare.pureTranslation x) = translations.operator x

namespace WightmanTheory

variable {H : HilbertSpace} {Labels : FieldLabels}

/-- W0: Hilbert-space covariance, the spectrum condition, and uniqueness of
the invariant vacuum. -/
structure W0 (theory : WightmanTheory H Labels) : Prop where
  spectralRepresentation : ∀ state : H.carrier, ∀ momentum : Spacetime,
    charFun (theory.energyMomentum.diagonal state) momentum =
      inner ℂ state (theory.translations.operator momentum state)
  positiveEnergy :
    theory.energyMomentum.projection forwardConeᶜ = 0
  uniqueVacuum (state : H.carrier) :
    (∀ x, theory.translations.operator x state = state) →
      ∃ scalar : ℂ, scalar • theory.fields.vacuum.1 = state

/-- W1: fields are tempered operator-valued distributions on a common dense
invariant domain, with the vacuum cyclic. -/
structure W1 (theory : WightmanTheory H Labels) : Prop where
  domain : theory.fields.DomainAxioms
  adjoint : theory.fields.AdjointAxiom theory.adjointLabel

/-- W2: Poincaré covariance of the fields and their common domain. -/
structure W2 (theory : WightmanTheory H Labels) : Prop where
  labelIdentity (label : Labels.carrier) :
    theory.poincare.onLabels 1 label = label
  labelComposition (g h : theory.poincare.Symmetry)
      (label : Labels.carrier) :
    theory.poincare.onLabels (g * h) label =
      theory.poincare.onLabels g (theory.poincare.onLabels h label)
  domainInvariant (g : theory.poincare.Symmetry) :
    Set.MapsTo (theory.poincare.onStates g)
      (theory.fields.domain : Set H.carrier) theory.fields.domain
  vacuumInvariant (g : theory.poincare.Symmetry) :
    theory.poincare.onStates g theory.fields.vacuum.1 =
      theory.fields.vacuum.1
  fieldCovariance (g : theory.poincare.Symmetry)
      (label : Labels.carrier) (test : TestFunction)
      (state : theory.fields.domain) :
    theory.poincare.onStates g (theory.fields.field label test state).1 =
      (theory.fields.field (theory.poincare.onLabels g label)
        (theory.poincare.onTests g test)
        ⟨theory.poincare.onStates g state.1,
          domainInvariant g state.2⟩).1

/-- W3: local commutativity at spacelike separation. -/
structure W3 (theory : WightmanTheory H Labels) : Prop where
  locality : theory.fields.LocalCommutativity

/-- The four Wightman axioms are separate fields so the Comparator checks
each one explicitly. -/
structure Axioms (theory : WightmanTheory H Labels) : Prop where
  w0 : W0 theory
  w1 : W1 theory
  w2 : W2 theory
  w3 : W3 theory

end WightmanTheory

end YangMills

end
end

-- ===== OpenAI WilsonLattice.lean, text unchanged
section

/-! Wilson expectations on periodic four-dimensional lattices and their ordered continuum limits. -/
set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory TopologicalSpace Filter Set
open scoped Topology BigOperators Distributions Matrix.Norms.Frobenius

abbrev Site (l : ℕ+) := Axis → ZMod l.val
abbrev Configuration (g : GaugeGroup) (l : ℕ+) := (Site l × Axis) → g.image
abbrev Directions := {p : Axis × Axis // p.1 < p.2}

namespace GaugeGroup
instance (g : GaugeGroup) : MeasurableSpace g.image := borel _
instance (g : GaugeGroup) : BorelSpace g.image := ⟨rfl⟩
end GaugeGroup

def plaquette {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (x : Site l)
    (i j : Axis) : g.image :=
  U (x,i) * (U (x + Pi.single i 1,j) *
    ((U (x + Pi.single j 1,i))⁻¹ * (U (x,j))⁻¹))

def wilsonEnergy {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions,
    (1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ))

def wilsonLaw (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) :
    Measure (Configuration g l) :=
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let density := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  prior.withDensity fun U => ENNReal.ofReal (density U / ∫ V, density V ∂prior)

structure WilsonFamily (g : GaugeGroup) where
  period : ℕ → ℕ+
  denominator : ℕ → ℕ+
  periodStrict : StrictMono fun p => (period p).val
  denominatorStrict : StrictMono fun N => (denominator N).val
  beta : ℕ → ℕ → ℝ
  haar : Measure g.image
  probability : IsProbabilityMeasure haar
  invariantHaar : haar.IsHaarMeasure
  Token : Type
  insertion (N p : ℕ) : Token → Site (period p * denominator N) →
    Configuration g (period p * denominator N) → ℂ

namespace WilsonFamily
variable {g : GaugeGroup} (C : WilsonFamily g)
def mesh (N : ℕ) := ((C.denominator N).val : ℝ)⁻¹
def place (N p : ℕ) (y : Site (C.period p * C.denominator N)) : Spacetime :=
  WithLp.toLp 2 fun i => C.mesh N * (ZMod.valMinAbs (y i) : ℝ)

def finiteMoment (N p : ℕ) {n : ℕ} (labels : Fin n → C.Token)
    (x : Fin n → Site (C.period p * C.denominator N)) : ℂ :=
  ∫ U, ∏ i, C.insertion N p (labels i) (x i) U
    ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar

abbrev separated := YangMills.separated
abbrev SeparatedTest := YangMills.SeparatedTest

def suitable (p : ℕ) {n : ℕ} (t : SeparatedTest n) : Prop :=
  tsupport t ⊆ {x : Points n | ∀ i a, -((C.period p).val / (2:ℝ)) < x i a ∧
    x i a < (C.period p).val / (2:ℝ)}

def smear (N p : ℕ) {n : ℕ} (v : Fin n → C.Token) (t : SeparatedTest n) : ℂ :=
  (C.mesh N : ℂ) ^ (4*n) * ∑ x : Fin n → Site (C.period p * C.denominator N),
    t (WithLp.toLp 2 fun i => C.place N p (x i)) * C.finiteMoment N p v x

/-- Full mesh limit at each suitable fixed physical volume; then the
infinite-volume limit along the indicated strictly increasing sequence. -/
def Converges (volumeOrder : ℕ → ℕ)
    (unselected : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) : Prop :=
  ∀ n (v : Fin n → C.Token) (t : SeparatedTest n),
    (∀ᶠ k : ℕ in atTop, C.suitable (volumeOrder k) t) ∧ ∃ row : ℕ → ℂ,
    (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
    Tendsto (fun k => row (volumeOrder k)) atTop (𝓝 (∫ x, t x * unselected v x))
end WilsonFamily
end YangMills
end
end

-- ===== OpenAI CorrelationHierarchy.lean, text unchanged
section

/-! Euclidean correlations of the Wilson fields, their phase decomposition, the OPE and the centered trace test. -/
set_option autoImplicit false
noncomputable section
namespace YangMills
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators InnerProductSpace Distributions Classical NNReal ContDiff

/-- A fixed finite lattice stencil for each insertion works at every spacing and volume. -/
structure WilsonRegularity {g : GaugeGroup} (C : WilsonFamily g) : Prop where
  running : ∃ slope : ℝ, 0 < slope ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p / Real.log (C.mesh N)⁻¹ - slope| < ε
  continuous (N p v x) : Continuous (C.insertion N p v x)
  invariant (N p v x) (t : Site (C.period p * C.denominator N) → g.image) (U) :
    C.insertion N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) =
      C.insertion N p v x U
  localSupport (v : C.Token) : ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
    let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
    ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
      C.insertion N p v x U = C.insertion N p v x V

structure Hierarchy {g : GaugeGroup} (C : WilsonFamily g) where
  H : HilbertSpace
  labels : FieldLabels
  theory : WightmanTheory H labels
  Field : ℕ → Type
  [fieldAdd (d : ℕ) : NormedAddCommGroup (Field d)]
  [fieldSpace (d : ℕ) : NormedSpace ℂ (Field d)]
  [fieldFinite (d : ℕ) : FiniteDimensional ℂ (Field d)]
  toLabel (d : ℕ) : Field d →ₗ[ℂ] labels.carrier
  project : C.Token → (Σ d, Field d)
  Character : Type
  [characterMetric : MetricSpace Character]
  [characterSets : MeasurableSpace Character]
  [characterBorel : BorelSpace Character]
  [characterCompact : CompactSpace Character]
  phaseMeasure : Measure Character
  selected : Character
  correlation {n : ℕ} : Option Character → (Fin n → Σ d, Field d) → Points n → ℂ
  continuation {n : ℕ} : (Fin n → Σ d, Field d) → (Fin n → ℂ) → (Fin n → Space) → ℂ
  Channel : ℕ → Type
  [finiteChannels (d : ℕ) : Fintype (Channel d)]
  channelField (d : ℕ) : Channel d → Field d
  coefficient {I : Type} [Fintype I] (a : I → Σ d, Field d) (j : ℕ) :
    Channel j → (I → Spacetime) → Spacetime → ℂ
  stress : Axis → Axis → Field 4
  unitAtFour : Field 4
attribute [instance] Hierarchy.fieldAdd Hierarchy.fieldSpace Hierarchy.fieldFinite
  Hierarchy.finiteChannels Hierarchy.characterMetric Hierarchy.characterSets
  Hierarchy.characterBorel Hierarchy.characterCompact

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

abbrev Tag := Σ d, T.Field d

/-- Enumerate the union of the insertion and spectator slots once, then read the hierarchy. -/
def grouped {I J : Type} [Fintype I] [Fintype J] (s : Option T.Character)
    (a : I → T.Tag) (x : I → Spacetime) (b : J → T.Tag) (y : J → Spacetime) : ℂ :=
  let slots := (Fintype.equivFin (I ⊕ J)).symm
  T.correlation s ((Sum.elim a b) ∘ slots) (WithLp.toLp 2 ((Sum.elim x y) ∘ slots))

def weight {I : Type} [Fintype I] (a : I → T.Tag) : ℝ := ∑ i, ((a i).1 : ℝ)

def Within {I : Type} (r M η : ℝ) (x : I → Spacetime) (o : Spacetime) : Prop :=
  (∀ i, ‖x i - o‖ ≤ M*r) ∧ (∀ i j, i ≠ j → η*r ≤ ‖x i - x j‖)
def Clear {J : Type} (o : Spacetime) (y : J → Spacetime) (c : ℝ) : Prop :=
  (∀ i, c ≤ ‖o - y i‖) ∧ (∀ i j, i ≠ j → c ≤ ‖y i - y j‖)

/-- Sum of the physical OPE through output dimension `h` with the original spectator
insertions left in place at their physical positions. Includes the unit channel. -/
def truncatedWithSpectators {I J : Type} [Fintype I] [Fintype J] (h : ℕ)
    (s : Option T.Character) (a : I → T.Tag) (x : I → Spacetime) (o : Spacetime)
    (b : J → T.Tag) (y : J → Spacetime) : ℂ :=
  ∑ j : Fin (h+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
    T.grouped s (fun _ : Unit => ⟨j.val, T.channelField j.val i⟩) (fun _ => o) b y

structure OperatorProductExpansion : Prop where
  coefficients {I : Type} [Fintype I] (a : I → T.Tag) (M η ε : ℝ) :
    0 ≤ M → 0 < η → 0 < ε → ∀ j (i : T.Channel j), ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∀ x o, Within r M η x o → ‖T.coefficient a j i x o‖ ≤ r ^ ((j:ℝ) - T.weight a - ε)
  remainder {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (b : J → T.Tag)
      (M η c ε : ℝ) : 0 ≤ M → 0 < η → 0 < c → 0 < ε → ∀ D : ℕ,
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x o y, Within r M η x o → Clear o y c → ∀ s,
      ‖T.grouped s a x b y - T.truncatedWithSpectators D s a x o b y‖
        ≤ r ^ ((D:ℝ) + 1 - T.weight a - ε)

/-- Complex times and spatial positions in a continued n-point function. -/
abbrev ComplexTimes (n : ℕ) := Fin n → ℂ
abbrev SpatialPoints (n : ℕ) := Fin n → Space

/-- The tube of complex times with strictly ordered imaginary parts. -/
def orderedTube (n : ℕ) : Set (ComplexTimes n) :=
  {z | StrictMono fun i ↦ (z i).im}

/-- Continue a real configuration into ordered imaginary-time directions. -/
def complexShift {n : ℕ} (r : ℝ) (height : Fin n → ℝ)
    (x : Points n) : ComplexTimes n :=
  fun i ↦ (YangMills.time (x.ofLp i) : ℂ) +
    ((r * height i : ℝ) : ℂ) * Complex.I

/-- The purely imaginary times associated with a Euclidean configuration. -/
def imaginaryTimes {n : ℕ} (x : Points n) : ComplexTimes n :=
  fun i ↦ (YangMills.time (x.ofLp i) : ℂ) * Complex.I

/-- Spatial coordinates of a Euclidean configuration. -/
def spatialPoints {n : ℕ} (x : Points n) : SpatialPoints n :=
  fun i ↦ YangMills.spatial (x.ofLp i)

/-- The product test used to smear an `n`-point correlation. -/
def tensorTest {n : ℕ} (tests : Fin n → YangMills.TestFunction)
    (x : Points n) : ℂ :=
  ∏ i, tests i (x.ofLp i)

structure Reconstructed : Prop where
  axioms : T.theory.Axioms
  faithful : T.theory.fields.Faithful
  injective (d : ℕ) : Injective (T.toLabel d)
  acts : ∃ (a : T.Tag) (f : YangMills.TestFunction), T.theory.fields.field (T.toLabel a.1 a.2) f ≠ 0
  covers : Surjective (fun a : T.Tag => T.toLabel a.1 a.2)
  represents : Surjective T.project
  normalized : IsProbabilityMeasure T.phaseMeasure
  fullSupport : T.phaseMeasure.IsOpenPosMeasure
  permutation (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag)
      (x : Points n) (hx : x ∈ WilsonFamily.separated n) (π : Equiv.Perm (Fin n)) :
    T.correlation s (a ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = T.correlation s a x
  smooth (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) :
    ContDiffOn ℝ ∞ (T.correlation s a) (WilsonFamily.separated n)
  characterContinuity {n : ℕ} (a : Fin n → T.Tag) (x : Points n)
      (h : x ∈ WilsonFamily.separated n) : Continuous (fun i => T.correlation (some i) a x)
  mixture {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (h : x ∈ WilsonFamily.separated n) :
    (∫ i, T.correlation (some i) a x ∂T.phaseMeasure) = T.correlation none a x
  analytic {n : ℕ} (v : Fin n → T.Tag) (space : SpatialPoints n) :
    DifferentiableOn ℂ (fun z => T.continuation v z space) (orderedTube n)
  root {n : ℕ} (v : Fin n → T.Tag) (x : Points n) (h : StrictMono fun i => time (x i)) :
    T.continuation v (imaginaryTimes x) (spatialPoints x) = T.correlation (some T.selected) v x
  boundary {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, T.continuation v (complexShift r height x) (spatialPoints x) *
      tensorTest tests x) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests))

/-- The Euclidean contraction of the Ward-normalized tensor in the grade-four field space. -/
def stressTrace : T.Field 4 := ∑ μ, T.stress μ μ

/-- Center in the selected vacuum. Both the one-point function and the field are
evaluated in the same hierarchy as the anomaly two-point test below. -/
def centeredTrace : T.Field 4 :=
  T.stressTrace -
    T.correlation (some T.selected) (fun _ : Fin 1 => ⟨4, T.stressTrace⟩) 0 • T.unitAtFour

/-- Two insertions on the time axis at -r/2 and r/2. -/
def timePair (r : ℝ) : Points 2 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 (Fin.snoc (fun _ : Fin 3 => (0:ℝ))
    (Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) i))
def traceTwo (r : ℝ) := T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩) (timePair r)

/-- Elementary mass-shell kernels, including finite differential orders. -/
structure Mode where
  mass : ℝ≥0
  spatialOrder : ℕ
  timeOrder : ℕ
  numerator : Space → ℝ
  continuous : Continuous numerator
  homogeneous (p : Space) (r : ℝ) : 0 < r → numerator (r • p) = r^spatialOrder * numerator p
def Mode.kernel (m : Mode) (r : ℝ) (p : Space) : ℝ :=
  let E := Real.sqrt ((m.mass:ℝ)^2 + ‖p‖^2)
  1 / (2*E) * E^m.timeOrder * m.numerator p * Real.exp (-r*E)
structure Track where
  n : ℕ
  modes : Fin n → Mode
def wickProfile (terms : List (ℂ × Track)) (r : ℝ) : ℂ :=
  (terms.map fun (c,t) => c * ((∏ i, ∫ p : Space, (t.modes i).kernel r p : ℝ) : ℂ)).sum

structure TraceTest : Prop where
  /-- At fixed spectators the grade-four insertion is complex linear, so the tensor
  contraction and the vacuum subtraction are also read linearly in correlations. -/
  linearInsertion (s : Option T.Character) {n : ℕ} (x : Points (n+1))
      (_ : x ∈ WilsonFamily.separated (n+1)) (v : Fin n → T.Tag) :
    ∃ L : T.Field 4 →ₗ[ℂ] ℂ, ∀ a, L a = T.correlation s (Fin.cons ⟨4, a⟩ v) x
  /-- Inserting the identity deletes its slot on every separated Wilson or phase correlator. -/
  unitInsertion (s : Option T.Character) {n : ℕ} (x : Points (n+1))
      (hx : x ∈ WilsonFamily.separated (n+1)) (v : Fin n → T.Tag) :
    T.correlation s (Fin.cons ⟨4, T.unitAtFour⟩ v) x =
      T.correlation s v (WithLp.toLp 2 fun i : Fin n => x i.succ)
  /-- The selected Wightman field for this same unit acts as the identity on the common domain. -/
  unitOperator (f : YangMills.TestFunction) :
    T.theory.fields.field (T.toLabel 4 T.unitAtFour) f = (∫ x, f x) • LinearMap.id (R := ℂ)
  centered (f : YangMills.TestFunction) :
    inner ℂ T.theory.fields.vacuum.1
      (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0
  amplitudePositive : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  shortDistance : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
    (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))
  excludes (terms : List (ℂ × Track)) : ¬ T.traceTwo =ᶠ[𝓝[>] 0] wickProfile terms


end Hierarchy
end YangMills
end
end

-- ===== OpenAI StressTensor.lean, text unchanged
section

/-! Translation and rotation Ward identities for the physical stress tensor. -/
set_option autoImplicit false
noncomputable section
namespace YangMills
open Function Filter Set MeasureTheory
open scoped Topology ContDiff BigOperators Classical Matrix.Norms.Frobenius

namespace Ward
abbrev Rotation := ↥(Matrix.unitaryGroup Axis ℝ)
abbrev Generator := {A : Matrix Axis Axis ℝ // star A = -A}

/-- The ordinary orthogonal one-parameter subgroup with generator `A`. -/
def rotation (A : Generator) (t : ℝ) : Rotation :=
  ⟨NormedSpace.exp (t • A.val), by
    letI : NormedAlgebra ℚ (Matrix Axis Axis ℝ) := .restrictScalars ℚ ℝ _
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    change star (t • A.val) = -(t • A.val)
    rw [star_smul, star_trivial, A.property, smul_neg]⟩

def rotated {n : ℕ} (R : Rotation) (x : Points n) : Points n :=
  WithLp.toLp 2 fun i => Matrix.toEuclideanLin R.val (x i)

def prepend {n : ℕ} (y : Spacetime) (x : Points n) : Points (n + 1) :=
  WithLp.toLp 2 (Fin.cons y x.ofLp)

/-- A compact smooth cutoff locally equal to one at the first insertion;
all the other points lie outside its closed support. -/
def Window {n : ℕ} (x : Points (n + 1)) (χ : Spacetime → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 (x 0)] (fun _ => 1) ∧
  ∀ i : Fin n, x i.succ ∉ tsupport χ

def firstDerivative {n : ℕ} (a : Axis) (f : Points (n + 1) → ℂ) (x : Points (n + 1)) : ℂ :=
  fderiv ℝ f x (PiLp.single 2 0 (EuclideanSpace.single a 1))
end Ward

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The stress tensor is inserted at the integration variable `y`. -/
def shellCorrelation (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
    (v : T.Field d) (q : Fin n → T.Tag) (a b : Axis) (y : Spacetime) : ℂ :=
  T.correlation s (Fin.cons ⟨4, T.stress a b⟩ (Fin.cons ⟨d, v⟩ q)) (Ward.prepend y x)

def translationFlux (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
    (v : T.Field d) (q : Fin n → T.Tag) (χ : Spacetime → ℝ) (b : Axis) : ℂ :=
  - ∑ a : Axis, ∫ y : Spacetime,
    ((Maxwell.partialD a χ y : ℝ) : ℂ) * T.shellCorrelation s x v q a b y

def rotationFlux (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
    (v : T.Field d) (q : Fin n → T.Tag) (χ : Spacetime → ℝ) (A : Ward.Generator) : ℂ :=
  - ∑ a : Axis, ∑ b : Axis, ∫ y : Spacetime,
    ((Maxwell.partialD a χ y * Matrix.toEuclideanLin A.val (y - x 0) b : ℝ) : ℂ) *
      T.shellCorrelation s x v q a b y

/-- One action on local fields implements ordinary rotations of separated configurations.
The tensor whose flux gives the Ward identities is also the tensor used in the UV test. -/
structure StressWardLaws where
  derivative (d : ℕ) (a : Axis) : T.Field d →ₗ[ℂ] T.Field (d + 1)
  derivativeInsertion (s : Option T.Character) (d : ℕ) (a : Axis) (v : T.Field d)
      {n : ℕ} (x : Points (n + 1)) (hx : x ∈ WilsonFamily.separated (n + 1))
      (q : Fin n → T.Tag) :
    T.correlation s (Fin.cons ⟨d + 1, derivative d a v⟩ q) x =
      Ward.firstDerivative a (T.correlation s (Fin.cons ⟨d, v⟩ q)) x
  act (d : ℕ) : Ward.Rotation → (T.Field d ≃ₗ[ℂ] T.Field d)
  identity (d : ℕ) (v : T.Field d) : act d 1 v = v
  composition (d : ℕ) (R S : Ward.Rotation) (v : T.Field d) :
    act d (R * S) v = act d R (act d S v)
  continuous (d : ℕ) (v : T.Field d) : Continuous (fun R => act d R v)
  covariance (s : Option T.Character) (n : ℕ) (v : Fin n → T.Tag)
      (x : Points n) (hx : x ∈ WilsonFamily.separated n) (R : Ward.Rotation) :
    T.correlation s (fun i => ⟨(v i).1, act (v i).1 R (v i).2⟩) (Ward.rotated R x) =
      T.correlation s v x
  generator (d : ℕ) (A : Ward.Generator) : T.Field d →ₗ[ℂ] T.Field d
  infinitesimal (d : ℕ) (A : Ward.Generator) (v : T.Field d) :
    HasDerivAt (fun t => act d (Ward.rotation A t) v) (generator d A v) (0 : ℝ)
  symmetric (a b : Axis) : T.stress a b = T.stress b a
  divergence (b : Axis) : ∑ a : Axis, derivative 4 a (T.stress a b) = 0
  tensor (R : Ward.Rotation) (a b : Axis) :
    act 4 R (T.stress a b) =
      ∑ i : Axis, ∑ j : Axis, ((R.val i a * R.val j b : ℝ) : ℂ) • T.stress i j
  translation (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
      (hx : x ∈ WilsonFamily.separated (n + 1)) (v : T.Field d) (q : Fin n → T.Tag)
      (χ : Spacetime → ℝ) (window : Ward.Window x χ) (b : Axis) :
    T.translationFlux s x v q χ b =
      Ward.firstDerivative b (T.correlation s (Fin.cons ⟨d, v⟩ q)) x
  rotation (s : Option T.Character) {n d : ℕ} (x : Points (n + 1))
      (hx : x ∈ WilsonFamily.separated (n + 1)) (v : T.Field d) (q : Fin n → T.Tag)
      (χ : Spacetime → ℝ) (window : Ward.Window x χ) (A : Ward.Generator) :
    T.rotationFlux s x v q χ A = T.correlation s (Fin.cons ⟨d, generator d A v⟩ q) x

end Hierarchy
end YangMills
end
end

-- ===== OpenAI VacuumReconstruction.lean, text unchanged
section

/-! The filtered field space and the Wightman reconstruction of each vacuum sector. -/
set_option autoImplicit false
noncomputable section
namespace YangMills

open Function Filter Set MeasureTheory
open scoped Topology BigOperators InnerProductSpace Distributions Classical ContDiff

namespace Reconstruction
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- The finite grades present a single filtered space of physical labels. Each
separated moment, in the Wilson mixture and at each character, is multilinear
on that space. In particular its value is independent of the presenting grades. -/
structure TableLaws (T : Hierarchy C) : Prop where
  filtration : Monotone (fun d => LinearMap.range (T.toLabel d))
  unitInGrade (d : ℕ) : T.toLabel 4 T.unitAtFour ∈ LinearMap.range (T.toLabel d)
  multilinear (s : Option T.Character) (n : ℕ) (x : Points n)
      (separated : x ∈ WilsonFamily.separated n) :
    ∃ moment : MultilinearMap ℂ (fun _ : Fin n => T.labels.carrier) ℂ,
      ∀ v : Fin n → T.Tag, T.correlation s v x =
        moment (fun i => T.toLabel (v i).1 (v i).2)
  empty (s : Option T.Character) (v : Fin 0 → T.Tag) (x : Points 0) :
    T.correlation s v x = 1
  unit (s : Option T.Character) {n : ℕ} (v : Fin (n+1) → T.Tag)
      (x : Points (n+1)) (separated : x ∈ WilsonFamily.separated (n+1))
      (k : Fin (n+1)) (hk : T.toLabel (v k).1 (v k).2 = T.toLabel 4 T.unitAtFour) :
    T.correlation s v x = T.correlation s (v ∘ k.succAbove)
      (WithLp.toLp 2 (x.ofLp ∘ k.succAbove))

abbrev JointTest (n : ℕ) := SchwartzMap (Points n) ℂ

/-- With time last, the native Minkowski stress is −ζₐζᵦ times the Euclidean
Ward tensor, where ζ is −i on time and 1 on each spatial axis. -/
def wickAxis (a : Axis) : ℂ := if a = timeAxis then -Complex.I else 1

def minkowskiStress (T : Hierarchy C) (a b : Axis) : T.labels.carrier :=
  T.toLabel 4 ((-wickAxis a * wickAxis b) • T.stress a b)

open scoped Matrix.Norms.Frobenius

def lorentzMatrix (p : ProperLorentz) : Matrix Axis Axis ℝ :=
  fun a b => p.val.val (EuclideanSpace.single b 1) a

def affineVelocity (t : Spacetime) (V : Matrix Axis Axis ℝ) (x : Spacetime) (a : Axis) : ℝ :=
  t a + ∑ j, V a j * x j

/-- The continued grade-four stress implements the infinitesimal action of the
phase's Poincaré representation on its common field domain at finite cutoff. -/
structure ContinuedStress (T : Hierarchy C) {H : HilbertSpace}
    (A : WightmanTheory H T.labels) : Prop where
  symmetric (a b : Axis) :
    A.fields.field (minkowskiStress T a b) = A.fields.field (minkowskiStress T b a)
  tensor (p : A.poincare.Symmetry) (a b : Axis) :
    A.poincare.onLabels p (minkowskiStress T a b) =
      ∑ i, ∑ j, (((lorentzMatrix (A.poincare.coordinates p).1 i a *
        lorentzMatrix (A.poincare.coordinates p).1 j b : ℝ) : ℂ)) • minkowskiStress T i j
  conserved (b : Axis) (m : TestFunction) :
    ∃ dm : Axis → TestFunction,
      (∀ a x, dm a x = -Maxwell.partialD a (fun y => m y) x) ∧
      ∑ a, ((if a = timeAxis then 1 else -1 : ℝ) : ℂ) •
        A.fields.field (minkowskiStress T a b) (dm a) = 0
  implements (d : ℕ) (B : T.Field d) (γ : ℝ → ProperLorentz) (h0 : (γ 0).val = 1)
      (V : Matrix Axis Axis ℝ) (hV : HasDerivAt (fun τ => lorentzMatrix (γ τ)) V 0)
      (t : Spacetime) :
    ∃ W : ℝ → T.Field d, ∃ Wdot : T.Field d,
      (∀ τ, T.toLabel d (W τ) =
        A.poincare.onLabels (A.poincare.coordinates.symm (γ τ, 0)) (T.toLabel d B)) ∧
      HasDerivAt W Wdot 0 ∧
      ∀ (X : Set Spacetime), IsCompact X →
      ∀ (f : SchwartzMap ℝ ℂ), HasCompactSupport ⇑f →
        (∀ τ, ((f τ).re : ℂ) = f τ) → (∫ τ, f τ) = 1 →
      ∀ (c : SchwartzMap Space ℂ), HasCompactSupport ⇑c →
        (∃ o : Space, ∃ R : ℝ, 0 < R ∧ EqOn ⇑c (fun _ => 1) (Metric.ball o R) ∧
          ∀ x : Spacetime, time x ∈ tsupport f → spatial x ∉ Metric.ball o R →
            ∀ z ∈ X, x - z ∈ spacelike) →
        ∀ (m : TestFunction), tsupport m ⊆ X →
        ∃ J D : Axis → TestFunction,
          (∀ a x, J a x = (affineVelocity t V x a : ℂ) * (c (spatial x) * f (time x))) ∧
          (∀ a x, D a x = -Maxwell.partialD a (fun y => (affineVelocity t V y a : ℂ) * m y) x) ∧
          let charge := ∑ b, A.fields.field (minkowskiStress T timeAxis b) (J b)
          let field := A.fields.field (T.toLabel d B) m
          Complex.I • (charge.comp field - field.comp charge) =
            A.fields.field (T.toLabel d Wdot) m +
              ∑ a, A.fields.field (T.toLabel d B) (D a)

/-- One character's tube and joint tempered boundary, both multilinear on the
physical field labels. Tensor tests identify the boundary with the positive Hilbert
space vacuum functional of the same Wightman theory. -/
structure PhaseSource (T : Hierarchy C) (i : T.Character)
    (H : HilbertSpace) (A : WightmanTheory H T.labels) where
  axioms : A.Axioms
  faithful : A.fields.Faithful
  translations (x : Spacetime) (v : T.labels.carrier) :
    A.poincare.onLabels (A.poincare.pureTranslation x) v = v
  commonAdjoint : A.adjointLabel = T.theory.adjointLabel
  unitOperator (f : TestFunction) :
    A.fields.field (T.toLabel 4 T.unitAtFour) f =
      (∫ x, f x) • LinearMap.id (R := ℂ)
  stressAdjoint (a b : Axis) :
    A.adjointLabel (minkowskiStress T a b) = minkowskiStress T a b
  traceAdjoint : A.adjointLabel (T.toLabel 4 T.stressTrace) = T.toLabel 4 T.stressTrace
  centeredAdjoint : A.adjointLabel (T.toLabel 4 T.centeredTrace) = T.toLabel 4 T.centeredTrace
  wave (n : ℕ) : Hierarchy.ComplexTimes n → Hierarchy.SpatialPoints n →
    MultilinearMap ℂ (fun _ : Fin n => T.labels.carrier) ℂ
  surface (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => T.labels.carrier)
    (JointTest n →L[ℂ] ℂ)
  continuous (n : ℕ) (v : Fin n → T.labels.carrier) :
    ContinuousOn (fun p : Hierarchy.ComplexTimes n × Hierarchy.SpatialPoints n =>
      wave n p.1 p.2 v) (Hierarchy.orderedTube n ×ˢ univ)
  holomorphic (n : ℕ) (v : Fin n → T.labels.carrier) (space : Hierarchy.SpatialPoints n) :
    DifferentiableOn ℂ (fun z => wave n z space v) (Hierarchy.orderedTube n)
  euclidean (n : ℕ) (v : Fin n → T.Tag) (x : Points n)
      (ordered : StrictMono fun k => time (x k)) :
    wave n (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x)
      (fun k => T.toLabel (v k).1 (v k).2) = T.correlation (some i) v x
  sliceGrowth (n : ℕ) (v : Fin n → T.labels.carrier) :
    ∃ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (height : Fin n → ℝ) (gap : ℝ),
      gap ∈ Ioc 0 1 → (∀ a b : Fin n, a < b → gap ≤ height b - height a) →
      ∀ x : Points n,
        ‖wave n (Hierarchy.complexShift 1 height x) (Hierarchy.spatialPoints x) v‖ ≤
          K * gap⁻¹ ^ m
  integrable (n : ℕ) (v : Fin n → T.labels.carrier) (height : Fin n → ℝ)
      (ordered : StrictMono height) (r : ℝ) (positive : 0 < r) (f : JointTest n) :
    Integrable (fun x : Points n =>
      wave n (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) v * f x)
  boundary (n : ℕ) (v : Fin n → T.labels.carrier) (height : Fin n → ℝ)
      (ordered : StrictMono height) (f : JointTest n) :
    Tendsto (fun r : ℝ => ∫ x : Points n,
      wave n (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) v * f x)
      (𝓝[>] 0) (𝓝 (surface n v f))
  tensor (n : ℕ) (v : Fin n → T.labels.carrier) (tests : Fin n → TestFunction) :
    ∃ f : JointTest n, (∀ x, f x = Hierarchy.tensorTest tests x) ∧
      surface n v f = A.fields.vacuumExpectation v tests

/-- Wightman reconstruction in every phase, with the selected theory and its continuation identified on the same hierarchy. -/
structure Phases (T : Hierarchy C) where
  phaseTheory : T.Character → Σ H : HilbertSpace, WightmanTheory H T.labels
  continuedStress (i : T.Character) : ContinuedStress T (phaseTheory i).2
  source (i : T.Character) : PhaseSource T i (phaseTheory i).1 (phaseTheory i).2
  selectedTheory : phaseTheory T.selected = ⟨T.H, T.theory⟩
  selectedTube (n : ℕ) (v : Fin n → T.Tag) (z : Hierarchy.ComplexTimes n)
      (ordered : z ∈ Hierarchy.orderedTube n) (space : Hierarchy.SpatialPoints n) :
    (source T.selected).wave n z space (fun i => T.toLabel (v i).1 (v i).2) =
      T.continuation v z space
  characterContinuity (n : ℕ) (v : Fin n → T.labels.carrier) (f : JointTest n) :
    Continuous (fun i => (source i).surface n v f)

end Reconstruction
end YangMills
end
end

-- ===== our names for two of their notions
noncomputable section
open YangMills MeasureTheory Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff

/-- A window equals one near the first marked field and has compact smooth
support away from the spectator insertion points. -/
def TranslationWindow {n : ℕ} (x : Points (n + 1)) (χ : Spacetime → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 (x 0)] (fun _ => 1) ∧
    ∀ i : Fin n, x i.succ ∉ tsupport χ

/-- Correlation with a component of the stress tensor at a new first point. -/
def stressCorrelation {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (phase : Option T.Character) (stress : Axis → Axis → T.Field 4)
    {n : ℕ} (fields : Fin (n + 1) → T.Tag) (x : Points (n + 1))
    (a b : Axis) (y : Spacetime) : ℂ :=
  T.correlation phase (Fin.cons ⟨4, stress a b⟩ fields)
    (WithLp.toLp 2 (Fin.cons y x.ofLp))

theorem YangMills.Hierarchy.Reconstructed.wightman {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (h : T.Reconstructed) : T.theory.Axioms := h.axioms
end

end OpenAI

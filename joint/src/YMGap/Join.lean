import YMGap.Box
import YMGap.FiniteMass
import SylWilson
import SPPoints

/-! # One box controls the curve

If one box of bounded physical size passes the box test at every fine mesh, then the energy density of the
continuum theory decays on the lattice, uniformly in the cutoffs, and the theory has a positive and finite mass.

The steps from the box to the gap and to the single vacuum are José Cláudio da Silva Junior's (MIT licence), and
the step from one box to all larger boxes is SYLforge's theorem in his formal proof. The definitions are OpenAI's. -/

noncomputable section
open OpenAI YangMills YangMills.Wilson
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Join

variable {g : GaugeGroup} {run : Construction g} {B : Maxwell.Reference g}

/-- From the box test at level `0.008`. -/
theorem curve_of_seed (hR : run.Realizes B) (S : YangMillsMassGap.SeedPublic.SeedData run.family) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p) (v : run.family.Token) (gap M : ℝ),
      (run.refine p hp).hierarchy.project v = energy (run.refine p hp).hierarchy ∧
      Lat.LatticeDecay run.family v (p ∘ (run.refine p hp).indices) ∧ 0 < gap ∧ gap < M ∧
      (run.refine p hp).hierarchy.theory.energyMomentum.projection {q | 0 < time q ∧ time q < gap} = 0 ∧
      (run.refine p hp).hierarchy.theory.energyMomentum.projection {q | 0 < time q ∧ time q < M} ≠ 0 := by
  obtain ⟨p, hp, hpS, -⟩ := YangMillsMassGap.SeedPublic.lemma_P hR S
  obtain ⟨lattice, values, hF, hall⟩ := hR.2
  have L := hall p hp
  set T := (run.refine p hp).hierarchy
  have hgap := (HB114.bridge_seedData hR.1 S (fun k => hpS _) L).1
  haveI : Subsingleton T.Character := SPhase.subsingleton_of_seedData hR.1 S (fun k => hpS _) L
  obtain ⟨W⟩ := L.ward
  obtain ⟨P⟩ := L.vacuumSectors
  obtain ⟨v, hv⟩ := Lat.energy_token T L.reconstruction
  have hg : ∃ gap : ℝ, 0 < gap ∧ T.theory.energyMomentum.projection {q | 0 < time q ∧ time q < gap} = 0 :=
    ⟨_, hgap.1, hgap.2⟩
  obtain ⟨gap, M, h0, h1, h2, h3⟩ := mass_of_energy_decay T L.reconstruction L.trace W P
    ((mass_gap_iff_energy_decay T L.reconstruction L.trace W P).1 hg)
  exact ⟨p, hp, v, gap, M, hv, Lat.lattice_decay_of_gap T L.reconstruction L.trace W P hF
    (hp.comp (run.refine p hp).increasing) L.pointwise hv hg, h0, h1, h2, h3⟩

/-- **One box controls the curve.** From the box test at level `0.058`, on boxes of at least 256 sites. -/
theorem curve_of_box (hR : run.Realizes B) (S : E7SYL.RelaxedSeedData run.family) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p) (v : run.family.Token) (gap M : ℝ),
      (run.refine p hp).hierarchy.project v = energy (run.refine p hp).hierarchy ∧
      Lat.LatticeDecay run.family v (p ∘ (run.refine p hp).indices) ∧ 0 < gap ∧ gap < M ∧
      (run.refine p hp).hierarchy.theory.energyMomentum.projection {q | 0 < time q ∧ time q < gap} = 0 ∧
      (run.refine p hp).hierarchy.theory.energyMomentum.projection {q | 0 < time q ∧ time q < M} ≠ 0 :=
  curve_of_seed hR (E7SYL.seedData_of_relaxed
    (fun N p => SylWilson.sylPurity g _ (YangMillsMassGap.SeedPublic.beta_pos hR.1 N p)) S)

end YMGap.Join
end

#print axioms YMGap.Join.curve_of_seed
#print axioms YMGap.Join.curve_of_box

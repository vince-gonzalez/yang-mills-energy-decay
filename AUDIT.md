# Audit against the Clay problem

Vince Gonzalez, F-Keys Creative. 1 January 2027. The source is section 4 of Jaffe and Witten, *Quantum Yang–Mills Theory*.

**Result: the Clay problem is open. Of its two halves, existence is OpenAI's theorem, which we have not rebuilt. The mass gap is not proved, here or
anywhere we know of. What is proved here is what the gap follows from.**

The target is one Lean statement, `Clay.YangMillsExistenceAndMassGap` in `joint/src/YMGap/Clay.lean`.

## 1. Clause by clause

"OpenAI" means the public Lean project OpenAI-YM-20261104, theorem `jointExistence`. Its statement was read; its proof was not checked by us.

| The Clay text asks | Where it is in the target | Who proves it |
|---|---|---|
| Any compact simple gauge group | `∀ g, g.IsSimple`: every closed group of unitary matrices with a simple Lie algebra | OpenAI |
| A theory on R⁴ with axioms at least as strong as Wightman's | `Reconstructed.axioms`: W0 to W3, Hilbert space, positive energy, Poincaré covariance, locality | OpenAI |
| A vacuum that is unique up to a phase | `W0.uniqueVacuum` | OpenAI |
| Non-trivial | `acts`, `faithful`; the trace of the stress tensor has a nonzero two-point function (`TraceTest`) | OpenAI |
| It is Yang–Mills theory | `WilsonTrajectory`, `ContinuumLimit`: limit of the Wilson lattice, with the coupling running at the one-loop rate | OpenAI |
| Local fields match the gauge-invariant polynomials in the curvature | `Coordinates`, `MaxwellLimit`: the fields of each dimension match curvature polynomials at short distance | OpenAI, see 4 |
| Short distances agree with asymptotic freedom | `ultraviolet`, `trace` | OpenAI, see 4 |
| Stress tensor | `ward` | OpenAI |
| Operator product expansion | `ope`, `coefficients`, `fusionTrees` | OpenAI |
| No energy in (0, Δ) for some Δ > 0 | first half of `HasMass` | **open** |
| The mass is finite | second half of `HasMass` | proved here, `mass_finite` |

## 2. Fakes that the target rejects

A statement can be too weak: a proof of it may have nothing to do with Yang–Mills theory. We tested the target against the ways this happens.

| Fake | Why it fails | Lean |
|---|---|---|
| Lattice fields that are constants or ignore the links, with an unrelated theory as the limit | The lattice field of the trace must depend on the links, at infinitely many periods and meshes | `Clay.trace_sees_gauge_field` |
| A limit whose lattice correlations are trivial while one chosen vacuum is not | The lattice limit itself has the short-distance law of the trace | `Clay.lattice_trace_law` |
| A theory without energy, where "no energy in (0, Δ)" is empty | There is energy in (0, M) | `mass_finite` |
| A free field | Its two-point functions are pure powers, without the factor `1/log²` that `TraceTest` asks for | not in Lean |

The first two kinds do satisfy the statement used on lefttosolve.com. That was reported there on 24 December 2026 by another participant (issue 355281), with a
Lean proof. That statement is not used here.

## 3. What is proved about the gap

All for theories that satisfy OpenAI's conclusion, with the axioms `propext`, `Classical.choice` and `Quot.sound` only.

1. **The whole problem is existence and the decay of one function** (`Clay.clay_iff_curve`). This is an equivalence, so nothing is lost.
2. **First route: partition functions.** Existence and the box inequality give the Clay problem (`Clay.clay_of_box`). The inequality is
   `2 log Z(L × (2L)³) - log Z((2L)⁴) ≤ 0.058`, for one box of bounded physical size, at infinitely many periods and meshes.
3. **Second route: one measure.** Existence and the block inequality give the Clay problem (`Blocks.clay_of_blocks`). The block inequality bounds the variance of a function of a
   large block by the sum of its variances over blocks of bounded physical size, with a constant that does not depend on the mesh, and
   bounds the energy density seen from outside its block. The one-point functions need no hypothesis (`Blocks.mean_shift`).
4. **The box cannot be small** (`Small.small_boxes_fail`). There is a length `ℓ > 0` such that at all large periods and all fine meshes every box of at least 256 sites
   and of physical size at most `ℓ` **fails** the test. This has no hypothesis about the gap. The reason: a box of size `ℓ` that passes gives a gap of at least
   `c/ℓ` (`Small.gap_of_good`), and the mass is finite. So the inequality is a statement about a definite physical size. It
   cannot be obtained by going to short distances, where the coupling is small.

5. **The level 0.058 is not the difficulty** (`Level.level_free`). The box inequality at `0.058` and at any smaller positive level are equivalent. Once a box
   passes, every larger box passes, and better (`Level.larger`, SYLforge's theorem).
6. **All or nothing** (`Level.fails_everywhere`, `Level.passing_size`). If the inequality is false, then for every size `b`, at all large periods and
   fine meshes, every box of size up to `b` has a box number above `0.058`. If it is true, there is a size above which all boxes pass, at infinitely many periods and meshes.

7. **The block inequality from patches of bounded size** (`Patches.clay_of_patches`, `Patches.variance_of_patch`, `Patch.knabe`, `Patch.upgrade`). The block
   inequality asks for functions of ever larger blocks. It follows from an inequality about patches that hold a bounded number of blocks, averaged over the
   position of the patch, with a margin over the loss at the patch boundaries. The argument is Knabe's for quantum spin chains (J. Stat. Phys. 52, 1988),
   applied to the block averages of the Wilson measure. The patch inequality is open at weak coupling.
8. **The patch inequality holds at strong coupling** (`Strong.patch_strong`), for blocks with a fixed number of links, on every periodic lattice. This shows that the
   inequality is not contradictory. It is not progress towards the continuum: there `β` grows and the blocks get more links, and the proof needs the opposite.
   Gaps at strong coupling are known (Osterwalder and Seiler, 1978).
9. **A weaker second hypothesis** (`Slab.clay_of_slabs`). The patch route also needs a bound on the energy density seen from outside its block. A bound seen
   from outside a slab in time is enough. For a region that is half of the periodic box such a norm is a two-point function (`Mirror.mirror`). For
   slabs of fixed thickness in a large box, which the theorem needs, the bound is open.
10. **A weaker first hypothesis** (`Weight.clay_of_weighted`). The blocks of a patch may have weights that fall off towards the boundary. Sharp patches are a special case
   (`Weight.weighted_of_patch`). The idea is from Gosset and Mozgunov for spin chains (2016). The inequality is open at weak coupling.
11. **One rate for the whole lattice** (`Rate.one_rate`). The patch inequality alone gives exponential decay of all `L²` functions separated in time, at a rate per unit of length that
   does not depend on the mesh, the coupling, the period or the group. The second hypothesis is needed only to pass to the continuum.

**A way around the second hypothesis (argued by hand, not in Lean, not refereed).** Suppose that the variance inequality holds with one constant on lattices of spatial side `p` and every length in time, and that
the box number `2 log Z(p) - log Z(2p)`, at spatial side `p`, is at most some constant `K`, which need not be small. Then some vacuum of the continuum theory should have a mass gap:

- By 11, for a long time direction, the transfer matrix at spatial side `p` has a gap `γ` that does not depend on the mesh.
- The part of the two-point function of the energy density that comes from the ground state then decays like `exp(-γ n)`, with a constant bounded by the two-point function at one unit of time.
- The box number bounds `Tr exp(-pH)` by `exp K` (`H` with ground energy 0). So the ground state is at most `exp K` times the periodic state, as a form on functions of positive time.
- This passes to the limit. The ground state becomes an average over the vacua with a bounded weight, and the vacua with positive weight inherit the decay.

Points that need care, with the repair by hand: the one-point function of the unsmeared field is bounded through a smeared field and translation invariance; the ground states converge along a
subsequence, because they are dominated by the periodic states; rotation invariance comes from the vacua and not from the ground state. The gap is found in some vacuum. OpenAI's definitions carry a theory for every vacuum and name one
of them as selected (`Hierarchy.selected`). Whether the selection can be changed inside a construction is not checked. The last step also needs that bounded operators which commute with the fields are functions of the vacuum.

**Conjecture (not proved).** For every compact simple group there are a block size, a patch size and a margin, in physical units, for which the averaged patch
inequality holds at infinitely many periods and meshes. With the bound on the insertion and existence it gives the Clay statement.

Why the average matters: asked of each patch alone, with the links around it frozen, the inequality is probably false at weak coupling. In a line of SU(2) links
beside frozen links (`numerics/trap.py`) there are two equal minima, and the walls between them cost about 0.75 times the coupling `beta`
for both lengths tried. So a patch can be trapped by its surroundings for a time that grows exponentially in `beta`. This is a toy model and not a computation in the gauge theory. In the average over patches
the surroundings of one patch are the inside of others.

Two small models, solved exactly (`numerics/average.py`), show what the average can and cannot do. In the first a rare state traps its neighbours: one patch of
two sites in the worst surroundings has a gap of 0.005, and the average has 0.87. With patches of three sites the average is 0.96, above the 0.67 that is needed.
In the second the whole system has a slow mode at large `beta`. There the average fails too (0.14 where 0.40 is needed), as it must. So averaging
removes trapping by the surroundings and not a slow mode of the whole system. Whether the Wilson measure has such a mode at weak coupling is the open question.
We do not know whether the variance inequality with a constant independent of the period implies the patch inequality for large patches.

Sharp patches are large. For independent links and functions of one link (`numerics/patch_size.py`), the average beats the boundary loss with 320 blocks per side and not
with 160. This is the easiest case, and only one kind of function. With weights that follow a sine the same test passes from 38 blocks per side on, and with sharp patches
from 188 (`numerics/weights.py`). On an Ising ring of 10 sites (`numerics/weights_ring.py`, solved exactly) the margin was larger with sine weights in all 20 cases tried.

Calculated, not proved (`numerics/`):

- The argument from one box to larger boxes cannot be pushed far above 0.058. With small steps and the best choice of times it stops at about 0.064;
  with the times used now it stops at about 0.059. By the notes of da Silva Junior a massless theory has a box number of about 1.95, and two vacua give 0.69. So a better
  threshold will not prove the inequality.
- If the spectrum is the one seen in lattice simulations (glueball masses and string energies, rough values), the test should be passed from `L` of about
  0.9 fm on, in a box of side 1.8 fm. So the inequality is expected to be true at a moderate size. This is an estimate from physics and no evidence of a proof.

Both inequalities are open at the couplings that matter, and we have no proof of either. We think that the second is about as hard as the gap.

## 4. What is not checked

- OpenAI's existence proof. Only its statement is used.
- The agreement with perturbation theory beyond the statement. The public assessment of 10 November 2026 by the Yang–Mills group lists parts as under review.
- The lattice fields are not required to be polynomials in the lattice curvature. Only their limits are matched, at short distance.
- No mathematician has reviewed the work in this repository.
- Lean checks the proofs, not that the definitions say what the Clay text means. Section 1 is our reading.

## 5. What was rebuilt

On 1 January 2027, from empty folders, with Lean 4.33.1:

- the package `YMGap`: 31 of 31 modules;
- the joined proof in `joint/`: every new module compiled; the full build of all 223 modules from empty had not finished when this was written.

No `sorry`, no added axiom, no `native_decide`.

## 6. Earlier versions

The reduction from the whole theory to the energy density, the lattice limit, the sparse form and the block route were first written for the statement used on
lefttosolve.com. Here they are proved for OpenAI's definitions.

## 7. Credit

Existence and all definitions: OpenAI. From one box to all larger boxes: SYLforge. From there to the gap and one vacuum: José Cláudio da Silva
Junior. Infinitely many meshes: also Arhan Çanlı. Details are in the README and in the paper.

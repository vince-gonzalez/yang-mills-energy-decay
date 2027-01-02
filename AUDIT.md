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

12. **Half the time** (`Half.half_time`, `Half.clay_of_gap`, `Half.gap_iff_box`). A gap `κ` in physical units for the transfer matrix of one spatial box of side `4n`, and the bound
   `A(n) + 4 ≤ κ a n` for the box number at time `n` (`a` is the mesh), give the box inequality and so the Clay statement. `A(n)` is at most 64 times the ordinary number of the box of side `n`.
   The condition is equivalent to the box inequality, so it is a new form of the open problem and not a weaker problem.

13. **The patch inequality gives a gap** (`Bridge.gap_of_variance`, `Bridge.clay_of_long`). If the variance inequality holds with one constant on lattices with fixed sides in space and infinitely many
   lengths in time, the transfer matrix on these sides has a gap, at a rate per block that depends only on the block radius and the constant. With 12 this replaces the bound seen from outside a slab by a
   bound on one box number. The whole step is in Lean, for lattices with four different sides (`Stretch`), the trace formula for two times (`TwoTime`) and the limit of infinite time (`LongTime`).

14. **Blocks in single file** (`Rows.gap_of_rows`, `Rows.clay_of_rows`). In 13 a block may be a whole slab in time. The open inequality is then about a chain of blocks on a circle. It follows from the inequality for
   boxes with the constant times the number of boxes in a slab (`Rows.rows_of_boxes`), which does not depend on the mesh if the box has a bounded number of blocks.

15. **A gap does not give the inequality in general** (`Maze.maze`). For every window length and every `ε > 0` there is a symmetric positive random walk on a finite set whose eigenvalues other than the top one are at most `ε`,
   and for which the variance inequality over windows fails with every constant on every long circle. The walk moves in a space with many directions. In a short window the two ends fix the steps, so what a closed walk has
   added up along one direction cannot be changed in any window. By continuity (not in Lean) a walk with strictly positive steps has the inequality only with a constant as large as one likes, for the same bound on the gap. So no
   constant can depend on the gap and the window alone. This is no counterexample for a gauge theory, and it does not touch 13 and 14, which use the other direction. It means that the inequality may be harder than the gap.

16. **For gauge fields a gap gives the inequality for long blocks** (`Wall.rows_of_gap`). If the excited eigenvalues are at most `exp(-κ)` times the top one, the inequality for rows (radius 2, constant 4) holds for all block lengths `D` with
   `4E + 4 ≤ κ(D - 2)` and for infinitely many lengths in time. `E = 12 β |S|` for a box in space with `|S|` sites. The reason: on a lattice the kernel of one step is at least `exp(-E)` times its upper bound, so after about `4E/κ` steps a window has forgotten
   both ends, and no maze as in 15 can survive. On each fixed box the inequality therefore holds for some `D` without any assumption (`Wall.rows_exist`).
   **Limit.** In a box of fixed physical size `E` grows like `β` times the inverse cube of the mesh, so `D` times the mesh is not bounded. The condition in 14 needs blocks of bounded physical length. Whether a gap gives the inequality for such blocks is open,
   and so is the inequality itself. Going from a gap to the inequality and back by 14 loses a factor of order `E`.

17. **The box number is a mean square** (`Exchange.mean_cost`). Let `k` be the kernel of `N` steps. The mean of `(k(x,y)k(x',y') - k(x,y')k(x',y))²` over all ends, divided by `Z(2N)²`, equals `2(1 - exp(-A))` with `A = 2 log Z(2N) - log Z(4N)`, for every
   box in space. The box test `A ≤ 0.058` asks for a mean square of at most `0.1127`. The proof of 16 asks that the difference is at most a quarter of `k(x,y')k(x',y)` for all ends; then `A ≤ 0.033` (`Exchange.test_of_worst`).
   So one should not try to shorten the blocks in 16 by a better bound for all ends: such a bound already passes the box test at the length `2N`, and the box test gives the gap by itself. In a free massive field in a box the mean square tends to a limit when the mesh goes to zero. The
   bound for all ends fails there for every `N`, because the field is unbounded, while the inequality for rows holds. A proof of the inequality for rows in blocks of bounded physical length has to avoid the bound for all ends. No new case of either open inequality is proved here.

18. **Passing the box test makes a center twist almost free** (`Twist.twist_bound`, `Twist.center_free`). Let `k` be the kernel of `2N` steps and `c` a symmetry of the slices that preserves the measure and the kernel. Then `∫ k(x, c x) dx ≥ (2 exp(-A) - 1) Z(2N)`. For the
   multiplication of the links through a plane by a central element the left side is the partition function closed with a twist. At `A ≤ 0.058` the factor is at least `0.884`. This is a necessary condition, so it can refute the test in a box and cannot prove it. For groups with
   trivial center it says nothing. That a twist is free at weak coupling in large boxes is the confinement criterion which Tomboulis studied for SU(2); his proof has gaps (Ito and Seiler). So the box test at weak coupling contains that open problem.
19. **Scales instead of worst ends** (`Ladder.rows_of_scales`). If functions split into scales whose parts have the constants `a` (slowest) and `b > a` (the others), and the relative coupling of scale `j` to the slower ones is `ε_j`, the row inequality holds with the constant `2/a` as soon as
   `b/(b-a) Σ ε_j² ≤ 1/2`. The number of scales does not enter, and independent scales cost nothing. This avoids the bound for all ends of 16 and 17.
   **What is missing.** No such splitting is constructed for a gauge field. In a spin model with two scales (`numerics/ladder.py`) `ε` is proportional to the interaction `g`. If this also holds for the running coupling, `ε_j²` is of the order `1/j`, and its sum grows like the logarithm
   of the number of scales. So the plain splitting would just fail, and one needs scales with a smaller coupling, such as `g_j²`. This estimate is heuristic.

20. **The splitting can be built** (`Stairs.var_sum`, `Stairs.rows_of_stairs`). Take sets of links `Λ_0 ⊆ … ⊆ Λ_M`, where the last is the whole lattice. The differences of the averages given `Λ_j` are orthogonal, and the variance is the sum over them. If each difference has the constant
   `a` and `Σ_j ε_ij q_j ≤ ρ q_i` with positive weights `q` and `ρ < 1`, where `ε_ij` is the relative coupling of the energies of two parts, the row inequality holds with `1/(a(1-ρ))`. In 19 the sum of `ε_j²` over all scales had to be small. Here only a row sum matters, so the
   logarithm in 19 is not an obstacle if the coupling falls off with the distance of the scales.
   **What is missing.** Neither `a` nor `ρ` is bounded for a gauge field. For a free field (`numerics/staircase.py`, calculated) the values on sublattices, which correspond to sets of links, have row sums above 1. Averages over cells have row sums below 1 up to 128 points in one
   dimension and 32 in two, but the sums still grow slowly and the couplings do not fall off with the distance. So sets of links are probably the wrong scales, and the theorem would be needed for averages.

21. **Area law at a fixed cross-section** (`Surface.toll_sq`, `Surface.surface`, `Surface.surface_untwisted`). Let `Z(t,r)` be the box with sides `t`, `r` in a plane and `c`, `d ≥ 2` across it, and `D = Z - Z_z` the cost of a twist `z`, central with `z z = 1`. Then `0 ≤ D(t,r) = D(r,t)` and
   `D(2t,r) ≤ D(t,r)²/2` for even `t`. With `q = D(T,T) Z(2T,T) Z(T,T) / (2 Z(2T,2T))` and `L = 2^k T` it follows that `D(L,L) ≤ 2 q^((L/T)²) Z(L,L)`. Since `D ≤ Z`, `q < 1` follows from `Z(T,T)² Z(2T,T) < 2 Z(2T,2T)`.
   **What it does not say.** `c` and `d` are fixed. The rate `-log q / T²` may go to zero when they grow. The proof uses only the center element and positivity, so it holds for U(1) with `z = -1` too, where there is no confinement at weak coupling in four dimensions. So a bound
   that is uniform in the cross-section needs a property that separates SU(2) from U(1).
   **On the proof for SU(2)** (Tomboulis, arXiv:0707.2179). There the twisted and the untwisted box are replaced by coarser ones with parameters, and the last step needs one value of the parameter that serves both. Ito and Seiler (arXiv:0803.3019, section 3.2) show that the existence of
   this value is not proved, and that the same argument would seem to work for U(1). We do not close this gap. The theorem here avoids the step, at the price of the fixed cross-section. Inequalities from reflection positivity for twisted boxes are known, and we do not claim that the squaring is new.

22. **The width does not matter if the box test holds once** (`FullWidth.full_width`). Let `F = log Z - log Z_z` be the cost of the twist and `A` the number of the box test along one side across the plane, `A_z` the same for the twisted box. Then `F(2c) = 2 F(c) + A_z(c) - A(c)`. The twisted box has nonnegative
   eigenvalues along this side too (`Side.spec_across`: the twist is a positive weight on each slice), so `A_z(c) ≤ 8 (A(c/2) + F(c))²` when the bracket is at most 1. The box test at `L` makes `A` decay like `exp(-c/(100 L))` for all larger shapes whose sides are at most `2c` (this part is da Silva's induction). If the sides
   across grow like the square of the side of the plane, this is as small as an area law. The recursion is `F → 8 F⁴` for the plane and about `F → 81 F + 5760 η^(4^k)` for the four doublings across (`Thick.Data.core`). The last step covers all multiples of the cross-section, with the factor `m n` and no more.
   **What separates SU(2) from U(1) here** is only the box test at one size. Ito and Seiler (Theorem 2.2) quote as known, from Fröhlich and Spencer and from Guth, that for U(1) with `z = -1` at weak coupling the cost per area of the cross-section, for a large cross-section, is at least a constant over the area of the plane. They do not name the action. Where this holds, the box test fails at every size `L ≥ 256`. We did not prove it.
   **What it does not say.** The box test is a hypothesis and is open at weak coupling for every group. The theorem is about the free energy of a twist, which is 't Hooft's criterion. For Wilson loops see 23. That decay of correlations under all boundary conditions implies confinement
   for groups with a nontrivial center is a theorem of Chatterjee (arXiv:2006.16229). Here the hypothesis is one inequality between two partition functions, and the conclusion has an explicit rate.
23. **Wilson loops** (`Lasso.loop_twist`, `Lasso.lasso`). Let `v(a,b)` be the mean of `Re tr` around a loop with sides `a` in time and `b` in space over `d`, and `u(b)` the mean of `Re(tr P · conj tr P')` over `d²` for two lines around the box in time at distance `b`. Four steps, each a Cauchy-Schwarz inequality or a symmetry:
   `v(a,b)² ≤ |v(2a,b)|` for `2a ≤ T/2` (`Rect.rl_double`); `v(T/2,b)² ≤ d² u(b)` (`Rect.rl_half`); `u(b)² ≤ |u(2b)|` after an exchange of the two axes of the plane (`Turn.turn`, `Polar.sl_double`); and `u(T/2)² ≤ 2 (1 - Z_z/Z)` (`Polar.sl_odd`), since the trace along a line changes its sign under the twist `z = -1`.
   The kernel of one time step is used through positivity and symmetry only, so the first theorem holds at every `β ≥ 0`, and for U(1) too. The inequalities were first checked exactly in a small Z2 model.
   **What it does not say.** The loop has to lie in a box with equal sides in its plane, and its sides are this side over powers of two. The torus is finite; no infinite volume limit is taken. The first inequality is not new: Tomboulis (arXiv:0707.2179, equation 6.4) states one of this form for SU(2), for a rectangle of area `S` in a plane of area `A` with the power `S/A`, and gives Tomboulis and Yaffe, Commun. Math. Phys. 100 (1985) 313, as the source. We did not read that paper. Formalized here are a proof of the form above and its joint with 22. The box test stays a hypothesis.
24. **No fixed size passes at weak coupling** (`Horizon.cold`, `Horizon.loop_flat`, `Horizon.recede`, `Horizon.horizon`). Let the group contain `-1`. For each `L ≥ 256` there is a `β₀` such that the box test fails at `L` for all `β ≥ β₀`. Proof: take the torus of 22 with `T = 2^(d+1) N`, `N = 2400 L`, and the loop with both sides `N`.
   If the test holds, 23 gives `|W| ≤ d^(1/2^d) · 2 · 1/10 < 1/2`. On the other side the configuration space is compact, the loop is 1 on fields where every plaquette is 1, and the weight `exp(-β S)` concentrates near them, so `W ≥ 1/2` for large `β`.
   **What it means.** In the criterion for the mass gap the size `L` may depend on `β`, and it has to: a bound at a fixed number of sites cannot hold for all large `β`. A proof has to follow the scale as `β` grows. `β₀` is not computed, so no rate of growth for `L` is shown. Perturbation theory suggests that `L` grows exponentially in `β`; we did not prove this.
   **What it does not say.** It is not evidence against the mass gap, and it gives no size at which the test holds. It holds for U(1) too. Sizes below 256 are not covered.
25. **A step in the coupling** (`Climb.num_deriv`, `Climb.step`, `Climb.climb`, `Climb.climb_rate`). Let `A(β,L)` be the number of the box test and `J = ∂A/∂β`, which is the mean of `Σ (1 - Re tr U_p/d)` in the box with sides `2L` less twice that in the box with sides `L, 2L, 2L, 2L`. If `A(β,L) ≤ 0.058` then `A(β,2400 L) ≤ 10^(-10)` (from 22).
   So `A(·, 2400 L)` has room `0.057` before the test fails, and a bound `J ≤ C` gives the step `0.057/C` in `β`. `A(0,L) = 0` starts the climb. The bound is used only at points where the test holds, so the argument is not circular in the order of the steps.
   **What is open.** The bound on `J` at weak coupling. Without it only `|J| ≤ const · L⁴` is clear, and then the steps in `β` shrink too fast. At a phase transition with a diverging correlation length the bound must fail, since the conclusion fails. So it has to use what separates SU(2) from U(1).
   **Evidence, not proof** (`numerics/climb.py`, `numerics/climb_mc.py`). At the coupling where `A = 0.058`: for SU(2) in two dimensions `J` falls from 0.055 at `L = 2` to 0.00006 at `L = 64`; for the Ising model in two dimensions it grows from 1.2 at `L = 4` to 53 at `L = 256`. For SU(2) in four dimensions `J` is estimated as the slope of a
   dilute gas of glueballs times `d log(1/a)/dβ` from the table of string tensions of Fingberg, Heller and Karsch (hep-lat/9208012), `2.2 ≤ β ≤ 2.85`: 1.4 to 2.0, and 1.6 from asymptotic freedom. A direct simulation gave about 0.2 with an error of 0.2 at `L = 2`; at `L = 3` the noise was as large as the signal, so it decides nothing.
   **What it does not give.** The conclusion is the box test, and so a mass gap in lattice units, at every `β`. That alone is not the continuum mass gap: there the size `L a(β)` has to stay bounded, and the rate here, about `137 C` in the exponent, is far above the expected `2.7`. A continuum statement needs the right rate. See 27.
26. **The jump from convexity** (`Scale.drop`). `log Z` is convex in `β` and the box test number is not negative. So `h J(β) ≤ A(β) + 2h (E(β-h) - E(β))`, with the mean total action `E` of the half box. If the specific heat per site is bounded by `χ`, the best `h` gives `J` of order `L² √(χ A)`. This improves the trivial `L⁴`, and it is not enough:
   the steps in `β` are then of order `L^(-2)` and their sum is finite. The argument uses only convexity and positivity, which the Ising model and U(1) have too, and there a bound that does not depend on `L` is false at a transition with a diverging correlation length. So the attempt to prove the bound in 25 by these tools **failed**, and no argument that uses only these two properties can
   succeed. What is missing has to use the non-abelian group. In terms of the spectrum it is a bound on the change of the mean action between the vacuum and the lightest states by the mass itself, which physicists know as the trace anomaly. We have no proof.
   **Can the trace laws of the existence theorem give it?** Not as they are stated. `StressWardLaws` and `TraceTest` are laws for the correlations of the limit theory, after the mesh and the volume limits. The Ward laws keep the stress tensor away from the other fields, and the anomaly law is for `r → 0`. In the definitions `wilsonEnergy` occurs only in the weight `wilsonLaw`. No law relates it, or a derivative in `β`, to the stress tensor.
   The finite-volume laws (`FixedPointReturns`) are for boxes with four equal sides along the sequence of couplings. The jump also needs the half box, at every `β` from `b₀` on. A finite-mesh identity for the action density would have to be proved first.
27. **The climb at the right rate** (`Scale.barrier`, `Scale.true_scale`, `Scale.bounded_size`, `TrueScale.box_of_jump`, `TrueScale.clay_of_jump`). Let `l = log(1/A)`. If `J ≤ r(β) A (l + c √l)`, then `√l + c` falls at most like `exp(-R/2)`, `R' = r`. One climb from `b₀` at a fixed large size replaces the many steps of 25, so the factor 2400 is not paid again.
   The size `s ≥ 100 L₀ ((1.7 + c)² exp(R(β) - R(b₀)) + 1)` passes at `β`. `TrueScale.JumpCondition` collects the hypotheses: a start `b₀` where the test holds (for each `L₀` some `b₀ > 0` exists, `Scale.start`), the bound for the jump from `b₀` on, and `mesh ≤ K exp(-R(β))` for infinitely many periods and meshes.
   **What is open.** Both the bound and the condition on the mesh. How well does OpenAI's existence theorem fix `β` by the mesh `a`? An earlier version of this text said only up to a factor 2 (`WilsonTrajectory.bare`). That was wrong: `WilsonData.running` is sharper. It says `β / log(1/a) → 2b`, with `b` the one-loop coefficient (`wilsonOneLoop`), uniformly in the period. So `a = exp(-β/(2b) (1 + o(1)))`. This leaves an error `a^(±ε)` for every `ε > 0`, and the second condition allows only a constant factor.
   Three cases follow. The first two are in Lean, see 28. If `r ≤ ρ` for a constant `ρ < 1/(2b)`, the second condition holds, but then a box of physical size tending to 0 would pass the test, against `Small.small_boxes_fail`. So the first condition is false for such an `r`, if the theory exists. If `r ≥ ρ > 1/(2b)`, the second condition is false. At the expected rate, `r = 1/(2b) - κ/β` to two loops (`κ = 51/121` for SU(N)), the existence theorem as stated does not decide it. If `r` is larger than the true rate, the first condition is easier and the second fails. So the two have to match, up to an integrable error in `r`.
   **Is the shape of the bound reasonable?** In a dilute gas in four dimensions `A` is a power of `L` times `exp(-m L)`, and then `c √l` covers the power. With the glueball masses used in `numerics/passing_size.py` the needed `c` is 4.4 at `A = 0.058` and falls to 0.7 (`numerics/climb.py`). This is an estimate, not a proof. Near `β = 0` no such bound with an integrable `r` is expected, which is why the climb starts at
   `b₀ > 0`.
   **Does OpenAI's proof say more than its statement?** We read the construction of the coupling in the public source (commit `c1bb5a5`), not the whole proof. The bare coupling is tuned so that the effective coupling at unit length is a fixed number for every mesh (`reaches` in `lean/YM/RG/History.lean`). Each step changes the coupling by the one-loop term up to a drift
   (`Transfer`), and the drift of a step divided by the logarithm of its block size tends to 0 (`driftSmall`). The running law is derived from the sum of these drifts, which is only shown to be small compared with `log(1/a)` (`lean/YM/Extension/UV/Shoot.lean`). We found no bound for the sum itself and no two-loop law for the bare coupling. The matching theorem gives only
   the one-loop law for its measured coupling (`Measurement.oneLoop`). So the source that we read does not settle the condition on the mesh either. A law `β(m+1) - β(m) = (2b + κ'/β(m)) log(block) + e(m)` with `Σ |e(m)|` bounded would fix `a` up to a constant factor for the two-loop rate.
   **Is it circular?** The bound is a hypothesis about `β`-derivatives at points where the test holds. It does not assume that the test holds anywhere but at the start. But it is not weaker than the gap in any way that we can show.
28. **The rate is forced** (`SpeedLock.no_slow_jump`, `SpeedLock.no_fast_spacing`, `SpeedLock.speed_lock`). Uses `WilsonData.running`, 27 and `Small.small_boxes_fail`. If `r ≤ ρ < 1/(2b)` from some `β` on, the climb gives a passing box whose physical size tends to 0, which `small_boxes_fail` excludes. If `r ≥ ρ > 1/(2b)`, then `mesh · exp(R(β))` is unbounded.
   This is a test of consistency for 27. It proves neither condition. The case `r → 1/(2b)`, which is the expected one, stays open: there the running law leaves a factor that is smaller than every power of the mesh, and the condition needs a constant.
29. **From one mesh to all finer meshes** (`Handoff.size`, `Handoff.handoff`, `Handoff.handoff_one_loop`, `Handoff.clay_of_handoff`). This removes the condition on the mesh from 27 and puts a comparison of meshes in its place.
   **Where it comes from.** In OpenAI's proof (source as in 27) one step from a fine to a coarse lattice is a probability kernel (`StepData.IsKernel.total` in `lean/YM/RG/Block.lean`), so the partition function is the same at every level, without any counterterm (`History.partition_eq`). At unit length the coupling is a fixed number. Can the box test be done there? The number is the same at every level, because the partition functions are.
   So going to unit length alone proves nothing. What it suggests is to compare different meshes at one physical size.
   **The box shape.** In the source the lattices have four equal sides (`Site n`, one side `n`). The block map uses only the neighbourhood of each coarse site. So it makes sense for unequal sides that are multiples of the (odd) block size. We did not prove this, and the estimates in the source are for equal sides. The bare coupling there may also depend on the period, and it is tuned for each period separately. In the box test both boxes must have the same coupling.
   **The theorem.** Let `r ≤ ρ` from some `β` on, with `2bρ ≥ 1`. At mesh `a` the climb gives a passing box of physical size `y` at most of the order `a^(-(2bρ-1)-ε)`, at all periods at once. At a finer mesh and the same `y` the number grows by at most `K a^κ y^q` (`Handoff.Comparison`). If `q (2bρ - 1) < κ` this is small for one fine mesh `a`. Then `y` is fixed and the box passes at all the finer meshes of the comparison.
   The one-loop law is enough, because the factor `a^(±ε)` that it leaves is beaten by `a^κ`. By 28 the rate cannot be slower than `1/(2b)`, and for `r → 1/(2b)` every `κ > 0` and every `q` will do.
   **What is open.** The bound for the jump as in 27, and the comparison. The comparison is expected with `κ` up to 2, the usual size of lattice errors, because the coupling at unit length is held fixed. It is a statement about a box of bounded physical size when the mesh goes to zero, so it is of the kind that the existence proof treats. But the existence theorem says nothing about partition functions or the half box, and we have not derived it.
   **Is it circular?** For boxes larger than `a^(-κ/q)` the allowed error is larger than `K`. So the comparison asks for little at large distances. It does not assume that any box passes.
30. **Coupling against length** (`Thin.thin`, `Tile.long`, `Erosion.erosion`, `Erosion.one_box`, `Erosion.clay_of_erosion`). This replaces the bound for the jump in 27 by `∂A(t+1)/∂β ≤ r (t+1) (A(t) - A(t+1))`, where `A(t)` is the number of the box `t × (2S)³` (`Erosion.LengthBound`). It is asked only where `A(S) ≤ ε`, for one fixed `ε > 0`.
   **Correction.** The first version (commit 38e2888) asked for it in all boxes. At the one-loop rate that is probably false for SU(2). A flux string that wraps around the box has the energy `σ V`, which falls twice as fast as a mass when `β` grows. In an estimate with published masses (`numerics/length_gas.py`) the strings make up half of the number near 0.058, and the rate needed there is 1.2 times `d log(1/a)/dβ`. In boxes with a number below about 0.002 it is below 1 times. The proof did not need the small boxes: a continuity argument (`Thin.steady`) keeps the number below `ε/2` on the way.
   **Where it comes from.** Suppose that `A` depends on `m t` and `m V` only, with a mass `m(β)`, `r = -d log m/dβ`. Then `∂A/∂β = -r (t ∂A/∂t + V ∂A/∂V)`. So the inequality says that a wider box has a larger number, up to the step in `t`. This is a heuristic and it holds only near the continuum.
   **The proof.** The family `A(t)` is compared with `a + C (1 - e^(-(R(β)-R(b₀)))/2)^t`, which solves the equation with equality. This means that each unit of length is lost at the rate `r`. At the start long boxes have tiny numbers, also if they are wide (`Tile.long`: a box with sides `m T` costs at most `8 m³` times the largest of the boxes with sides `T` and `2T`). Boxes that lose almost all of their length are bounded by the volume, and their share is exponentially small.
   **The price.** The size has a factor `log` more than in 27. With the comparison of meshes in 29 this does no harm, because every power `κ > 0` beats it.
   **Is the inequality reasonable?** For free massive particles in any dimension it is true with `r = |d log m/dβ|` if `m` falls with `β`. The number is `Σ f(t w)` with `f(x) = -log tanh(x/2)` and `cosh w = 1 + (m² + k²)/2`. Then `m ∂w/∂m = m²/sinh w ≤ w`, because `w sinh w ≥ 2(cosh w - 1)`, and `f` is convex. We proved this on paper, not in Lean. `numerics/length.py` gives the rate that is needed in three more cases by exact formulas: SU(2) in two dimensions stays below `1/β` at the couplings and sizes tried; the Ising model in two dimensions below its transition needs about `1/(K_c - K)`, which is the rate of its correlation length.
   So the inequality does not exclude a transition. It fails for every bounded rate there, as it should. In four dimensions we have a simulation of SU(2) in boxes `n × 4³` (`numerics/length_mc.py`, 6 minutes on 6 cores). The rate needed is at most `0.45 ± 0.03` for `n = 3` and `2.1 ± 0.5` for `n = 4`, both at `β = 2.2`. There `d log(1/a)/dβ` is about 2.4 from published string tensions. So no violation is seen, but the margin for `n = 4` is smaller than the error, and these boxes are far smaller than those in the theorem. This is no evidence for large boxes.
   **Groups with a bulk transition.** Simulations with the action used here find a first-order transition at a finite `β` for SU(N) with `N ≥ 5` (see the introduction of arXiv:2306.14319 and the references there; not our result). If this is right, two phases coexist at that `β`, the number of large boxes tends to about `log 2 > 0.058`, and the inequalities in 27 and here fail for every bounded rate on an interval that contains it. So for these groups `b₀` has to be above the transition, and the start at `b₀`, which strong coupling gives for small `β`, is then a separate open condition.
   **One box at one mesh** (`one_box`). In principle a finite condition: one mesh, one size, and a comparison whose constants are known. The constants are not known, and by `Horizon.horizon` the size cannot be small.
   **Is it circular?** The inequality speaks about derivatives and does not assume that a box passes. We cannot show that it is weaker than the gap.
31. **The energy levels** (`Erosion.matched`, `Erosion.levels`, `Erosion.level_box`, `Erosion.clay_of_levels`). The number depends on the ratios `exp(-E)` of the eigenvalues of the transfer matrix to the largest. If `E₁ ≥ δ E₀` for levels matched one to one, then `Σ exp(-n E₁) ≤ Σ exp(-δ n E₀)`, and `log Σ exp(-s E₀)` is at most the number at `s` (`Half.le_exp`). This gives the factor 2. No derivative is used.
   **The matching is free.** Levels may cross. Any one-to-one matching is allowed, for instance by order. Narrow boxes are left out (`V ≥ 4096/δ`), because there the lowest level can be a wrapped string that is lighter than `δ` times the old gap.
   **Is it circular?** The lowest level is part of the hypothesis. So it contains the statement that the gap of the finite box falls at most like `exp(-R(β))`. It says what has to be proved about the spectrum; it is not a way around it.
32. **One refinement** (`Erosion.halved`, `Erosion.relay`). The errors `K a_M^κ y^q` are summed over the meshes from `N` on. Each mesh is at most half the one before (`denominatorStrict` and `divides`), so the sum is at most `K a_N^κ y^q/(1 - 2^(-κ))`. The same infinitely many periods have to serve all fine meshes. What remains open is one refinement at a fixed physical size, for the half box too.
33. **Averages are enough** (`Averages.gibbs`, `Averages.averages`, `Erosion.step`). For two positive weights on one space, `log ∫ e^g ≥ log ∫ e^f + ⟨g - f⟩_f`. It is used in the full box from the old to the new weight, and in the half box from the new to the old. So `A' - A ≤ 2 ⟨g - f⟩_{half, new} - ⟨g - f⟩_{full, old}`. The constant per cell cancels, because the full box has twice the cells.
   **What is gained.** No uniform bound on `g - f` is asked for. Rare rough fields, where the two actions may differ much, count only with their weight. **What is not gained.** On a space with one point the hypothesis is the inequality `A' ≤ A + 4 η v` itself. So it is not weaker than what it proves; it says in which form a block step can prove it.
   **What OpenAI's proof gives for it.** We read parts of the source at commit c1bb5a5. One step keeps the partition function exactly. So for boxes with four equal sides the two densities at unit length can serve as the weights. They are positive, see 36. There is an abstract argument (`Extension/UV/Tail.lean`) in which one block step shrinks differences to one third, and its conclusion is a limit without a rate. We found no use of this conclusion elsewhere in the source, and no statement that bounds the difference of two
   meshes by a power or by a summable sequence. The block sizes there have to grow without a bound (the field `logCost` in `RG/History.lean`), so a factor one third for each step would be summable but not a power of the mesh. That is why 34 asks only for a small sum. We also found nothing for the half box; 36 gives the step for it, but no estimates. We did not read the whole source.
   **Evidence** (`numerics/step2d.py`, calculated). SU(2) in two dimensions with exact block steps: the inequality holds in all 16 cases. In the larger boxes `η` falls by about 256 for each halving, which is the eighth power of the mesh, the square of the change of the action. In two dimensions there is no renormalisation beyond `β`, so this says little about four dimensions.
34. **One box and a sum** (`Erosion.Tallied`, `Erosion.tally`, `Erosion.clay_of_tally`). The steps of 33 are added at one physical size `y`, where the half box has `8 y^4` cells of side one. `0.008 + 0.05 ≤ 0.058`.
   **What it changes.** The bounds in 27, 30 and 31 on the change with `β` are not needed. They would show that boxes of a bounded physical size pass at **all** fine meshes. Here one mesh is enough, and the comparison does the rest. What is asked is (i) control of one box of fixed physical size when the mesh goes to zero, with a total error below 0.05, for the half box too, and (ii) one box that passes at one mesh, for infinitely many periods.
   **Is (ii) a finite computation?** In principle, for each group, if the constants in (i) are explicit and the couplings at this mesh stay in a small range for these periods. In practice no: the mesh has to be fine enough for (i), the box has at least 512 links in each direction, and a simulation is not a proof. For a given `β` we cannot prove that any size passes, except at strong coupling.
   **Is it circular?** Only in the sense that (i) and (ii) together give the gap. (i) alone does not: we expect it in the same form for massless free fields, which have no gap. We did not prove this. (ii) alone is a statement about one lattice.
35. **The energy levels: what was tried.** We looked for a bound on `-d log E/dβ` for the energies of a box and found none that is enough. `dE/dβ` is the difference of the mean action of one time step between the state and the vacuum. (a) Since the action is not negative, `-dE/dβ` is at most the mean action of the vacuum in one time slice, which grows like the volume. (b) Convexity gives steps in `β` of order `L^(-2)`, see 26.
   (c) If the state changed the action only inside a region of size `1/E`, by a bounded amount per site, this would give `-dE/dβ ≤ C E^(-3)`. That is a factor `E^(-4)` short, and the energy could reach zero at a finite `β`. This is a count and not a proof. What is needed is that the two means agree up to a multiple of `E` itself. So the attempt **failed**, and 34 is a way that does not use such a bound.
36. **One rule for every box shape** (`Template.Rule`, `Template.Rule.push_total`, `Template.Rule.push_nice`, `Template.blocked_total`, `Template.weights`, `Template.same_view`, `Template.Rule.next_view`). A rule has a block side `L`, finitely many cases for each coarse site and each coarse link with probabilities, a guess for the coarse link, and a continuous price for the noise. All read the field around the block, lifted to the infinite lattice. The sides of the box do not occur in the rule.
   **The proof.** The noise is a product of independent factors with integral 1, and the probabilities of the cases add up to 1. So the density of the coarse field for each fine field has integral 1, and the order of integration can be changed. The noise is at least a positive constant because the group is compact. So the blocked weight is between two positive constants, and its logarithm is bounded for each box.
   **Is OpenAI's step such a rule?** We compared by reading, not in Lean (`RG/Block.lean`, `RG/Patch.lean`, `RG/Measurable.lean` at commit c1bb5a5). Site cases: a point of a patch and an order of the axes, with the probability `frameMass` of the lifted field. Link cases: a point of a patch, with the probability `predictorMass` of the connector. The connector uses the frames at both ends, and the frame at the other end is a function of the lifted field moved by one block (`next_view`).
   The noise is `exp(-β · penalty · price)`. Measurability is proved there under the hypothesis `Branches`, which the source treats as something to be proved for the patch. Everything there depends on the sides only through the lift. The coarse sites are embedded in the same way.
   **What it does not give.** No estimate. The source bounds the blocked densities for boxes with four equal sides along its own couplings. For the half box we have the weight but no bound on it beyond those constants, which are useless in size. In the source the coupling may also depend on the period, and our box is much smaller than the period.
37. **The Tally Theorem with block steps** (`Erosion.MeanChange`, `Erosion.refined_of_blocks`, `Erosion.Moulded`, `Erosion.moulded`, `Erosion.clay_of_mould`). The physical size is a whole number `Y`, so that the blocks fit: the half box has the sides `Y, 2Y, 2Y, 2Y` on the lattice of unit side. The rules at mesh `a_M` have the total block side `1/a_M`. Such rules exist (`Template.straight` is an example), so the only open parts are the mean change and the passing box.
   **Is it weaker than the inequality for the numbers?** Not as a statement. A rule whose guess does not depend on the field gives a constant weight, and then the condition is the inequality `A' ≤ A + 32 η Y^4` itself. A good rule is a means to prove it. It is not an extra condition.
38. **Both boxes at the same point** (`Averages.Tame.deriv`, `Averages.counterweight`, `Averages.counterweight_local`). In 33 the two means are taken under different weights, the new one in the half box and the old one in the full box. Here both are taken at the same point `s` of the line `f + s (g - f)`. The derivative of `log ∫ e^(f + s(g-f))` is the mean of `g - f` at `s`, and the mean value theorem gives the bound. The change is assumed bounded, which holds for blocked weights by 36.
   **Free field test** (`numerics/free4d.py`, calculated). Blocked to the lattice of unit side, the bounds of 33 and of 38 are both close to the true change. With only one block step, on the fine lattice, the bound of 33 is useless and grows about 16 times per halving of the mesh, like the number of cells. The bound of 38 has the size of the true change: with mass 2 and the mesh 1/8 it is -0.058, and the true change is -0.072. So on a fine lattice the same point has to be used.
39. **Convergence instead of a rate** (`Erosion.settling`, `Erosion.Settles`, `Erosion.Settles.total`, `Erosion.Settled`, `Erosion.settled_box`, `Erosion.clay_of_settled`). The half box has `8 Y^4` cells and the full box twice as many, so a factor `e^(c_N)` per cell cancels in `2 log Z_half - log Z_full`. Dominated convergence gives the limits of the integrals. The limits must be positive, and this is a hypothesis.
   **What the existence proof has** (read at commit c1bb5a5, not run and not checked in Lean by us). Its effective density is `exp(v · sites - channels - activities) · gas` (`Rep.exponent` in `RG/History.lean`), so the constant it removes has the form needed here. `Flux.lacks` in `FullVolume/Fields/Cement.lean` states that the total of the density without this constant is a Cauchy sequence, under the hypotheses collected in `Flux`, and `lingers` in `FullVolume/Fields/Till.lean` bounds it below by a positive number. No rate is stated there.
   **What is missing.** (a) The half box. The source has four equal sides only. (b) The same constant `v` in both boxes. In the source it is a field of each history and may depend on the period, and we found no statement that it does not. (c) The coupling. In the source the box is the whole period and the coupling `beta N p` belongs to it. Here the box has a fixed size and `p` is large. (d) The inequality for the limit.
   **Where the difficulty is now.** (d) is about the limit theory at a large size. Nothing in this step makes it easier, and we expect it to be as hard as the mass gap itself. What is gained is that no error size in the mesh has to be calculated. We did not bound the error size for SU(2).
   **Update.** 40 and 41 remove (a) and weaken (b).
   **Is it weaker?** As in 37, a rule with a constant guess turns the convergence into convergence of the two partition functions, each divided by its factor.
40. **Only cubes** (`Cube.cuts`, `Cube.square_up`, `Cube.cube_nonneg`, `Cube.cube_decay`, `Cube.surplus`, `Cube.cube_iff_box`). `16 log Z(L,L,L,L) - log Z(2L,2L,2L,2L)` is `8 a + 4 b + 2 c + A`, where `a`, `b`, `c` and the box test number `A` are each of the form `2 log Z(t) - log Z(2t)` in one direction. Each is not negative, because `Z(t)` is a sum of `t`-th powers of numbers that are not negative, in every direction. The lattice is the same in all directions, so the sides can be exchanged.
   **The converse.** The induction behind the box test bounds all boxes of time length `S` with other sides between `2L` and `2S`. For `S ≥ 2L` this contains all four cuts.
   **Free field test** (`numerics/cubes.py`, calculated). The number of the cubes is about 4.2 times `A` when `A` is small, and about 13 times `A` at mass 0.01.
   **What it says about the limit.** Per cell, `log Z` of a cube falls with each doubling. The cubes pass if one cube has a surplus of at most `0.058/16 = 0.0036` over its bulk value (`surplus`, stated for larger cubes of sides `2^k L`). In physical terms this is the finite-size part of the free energy of one torus. We have no bound for it at weak coupling. This is the mass gap in another form, not a step towards proving it.
41. **Two cubes, each on its own** (`Cube.Settled`, `Cube.settled_cubes`, `Cube.clay_of_cubes`). As 39, without the half box.
   **The constant per cell.** We looked in the existence proof for a statement that its constant `v` is the same for two periods and found none. At each step it is changed by a mean over the sites of the box of logarithms at the identity (`vac` in `AnalyticBridge/VERIFIED_RESET_STEP/Evaluation.lean`), which can differ between boxes. We expect the difference to come only from terms that wrap around the box and from the coupling, but this is not proved. The theorem asks for an upper bound of the difference only.
   **The coupling.** For each period the existence proof has an arc of bare couplings for which the coupling at unit mesh lies in a fixed interval (`finite_coupling_arc` in `FullVolume/Stage/Coup.lean`), and convergence when that coupling converges (`Winter.convergence` in `FullVolume/Glide/Vac.lean`). On a fixed interval a subsequence converges, which is why meshes along a subsequence are allowed here. What is missing is that the bare coupling of a large period lies in the arcs of the two small tori.
   All of this was read at commit c1bb5a5, not checked in Lean by us.
42. **The surplus: what was tried** (`Cube.excess`, `Cube.cube_deriv`, `Cube.ledger_le`, `Cube.ledger`, `Cube.decoy`). We looked for a bound on the number of the cubes at weak coupling and found none.
   (a) *General arguments.* `decoy` is the function `Z = 2`, as for two vacua. It is symmetric and a sum of powers in every direction, and its number is `15 log 2` at every size. So these two properties alone give nothing. In `ledger` the excess is assumed integrable, which a continuous function is; continuity is not stated separately.
   (b) *U(1).* By 32 the box test would give small centre twists and an area law in the boxes there, for U(1) with `z = -1` too. Guth and Fröhlich and Spencer proved that U(1) does not confine at weak coupling in four dimensions (Guth for the Villain action; we know both results from abstracts and citations). So an argument that also works for U(1) at large `β` cannot be right. This comparison is an argument, not a Lean theorem.
   (c) *Coarser boxes with parameters*, as in 21. Write `log Z` of a cube as the number of cells times `F(α)` plus the logarithm for a coarse cube at strong coupling, with `α` chosen so that equality holds. The coarse part is small, so the number of the cubes is close to `16 L^4 (F(α_L) - F(α_2L))`. One `α` for both sizes is what is needed, and this is the open inequality again. It is the gap that Ito and Seiler describe, for two sizes in place of two twists.
   (d) *Simulation* (`numerics/cubes_mc.py`). Heat bath and overrelaxation, integrated over `β` by the trapezoidal rule, with finer steps at the crossover of SU(2) and at the transition of U(1). The errors are statistical only, and the errors at different `β` in one column are correlated. For U(1) the cubes with `L = 3` and `L = 4` agree from `β = 1.2` on. For SU(2) the number falls from `L = 3` to `L = 4` by `12.4 ± 2.6` at `β = 2.4`. From `β = 3` on the fall is about two standard errors only.
   This is what asymptotic freedom predicts: the larger cube has the stronger coupling. What is missing is a proof that the number falls by a definite amount at each doubling until it passes, which is the hypothesis of 11.

**What this costs.** The inequality is asked for on lattices that are long in time, not only on cubes. The constants ask for a minimal box. With 13, for block radius 1 and margin 1, it has about 1.5e14 blocks in the length `n`, whatever the box
number is; with 14 about 6e3. The physical size of the box may be any fixed length. Two inputs stay open at weak coupling: the patch inequality, for boxes or for rows, and the bound on the box number.

**What two solvable models say** (`numerics/rows_free.py`, calculated, not proved). For free modes the constant in the inequality for rows is set by the slowest mode. It stays bounded when the mesh goes to zero, and fast modes do not
make it worse. For two states with a barrier it grows when the gap closes. So the inequality for rows has no extra difficulty from short distances in these models. It is not a way around the gap of one box, and by 15 it may ask for more than that gap.

**Two small SU(2) gauge models** (`numerics/rows_su2.py`, calculated, not proved): one plaquette, and the periodic box with one site and two directions, both with continuous time. With the block length measured in units of the inverse gap, the constant was within 17 percent
of that of a free mode in all cases tried, from strong to weak coupling (`g²` from 8 to 0.1 for the plaquette, 8 to 0.7 for the periodic box). On the periodic box all functions were tested only for blocks of one inverse gap and `g²` from 8 to 2, and only sums over times elsewhere. So in these models the constant followed the gap. By 15 this is not a general fact. But the gap
of the periodic box itself falls from 2.9 to 0.08 between `g² = 8` and `g² = 1`. That is the real difficulty, and it is why the box must be large. These models have one site or one plaquette, in 2+1 dimensions, and only functions of gauge-invariant slices were tested. They say nothing about large boxes or the continuum.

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
- the joined proof in `joint/`: 300 of 300 modules. The first 223 were built from empty; the later 77 were added to the same folder as they were written.

No `sorry`, no added axiom, no `native_decide`.

## 6. Earlier versions

The reduction from the whole theory to the energy density, the lattice limit, the sparse form and the block route were first written for the statement used on
lefttosolve.com. Here they are proved for OpenAI's definitions.

## 7. Credit

Existence and all definitions: OpenAI. From one box to all larger boxes: SYLforge. From there to the gap and one vacuum: José Cláudio da Silva
Junior. Infinitely many meshes: also Arhan Çanlı. Details are in the README and in the paper.

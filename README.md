# The mass gap of Yang–Mills theory is the decay of one function

Vince Gonzalez, F-Keys Creative. Lean 4.33.1 with Mathlib. The paper is `paper/paper.tex`.

## Proved

For the four-dimensional Yang–Mills theories built from the Wilson lattice in
[OpenAI-YM-20261104](https://github.com/yang-mills-group/OpenAI-YM-20261104), on the definitions given there:

1. **`mass_gap_iff_energy_decay`** The theory has a mass gap if and only if the correlation of the energy density with itself, at one
   place and at Euclidean times `0` and `τ`, tends to a constant exponentially fast in `τ`.
2. **`mass_gap_iff_stress_decay`** The same with all components of the stress tensor and all positions.
3. **`Lat.lattice_iff_uniform`** Exponential decay of one two-point function on the Wilson lattice, uniform in the cutoffs and in physical
   units, holds if and only if all vacua of the limit have the decay in 1 at one rate.
4. **`Lat.mass_gap_of_lattice_decay`** That lattice decay implies the mass gap.
5. **`Lat.sparse_iff_uniform`, `Lat.mass_gap_of_sparse_decay`** Less is enough, and it is equivalent to 3: for infinitely many times `n`, on
   infinitely many boxes and for infinitely many meshes, `|G(n) - G(n+1)| ≤ exp(-κ n)`. No constant in front, nothing subtracted.
6. **`Lat.CM.rate_le`** Every single time bounds the rate of decay from above, by `log (D(n) / D(n+1))`.
7. **`mass_finite`** The theory has energy between zero and some finite number, without any assumption of decay. So with the decay the mass is
   positive and finite (`mass_of_energy_decay`).
8. **`Lat.lattice_decay_iff_gap`** In a theory with one vacuum, the lattice decay of 3 is the mass gap.
9. **`Box.box_gap`** If a box passes the test `2 log Z(t) - log Z(2t) ≤ 0.058` and has physical length at most `ℓ`, every excited state
   of that box has energy at least `2.8/ℓ`, whatever the mesh. The test is equivalent, up to a factor 2, to a bound on the weight of the excited
   states (`Box.vacuum_of_test`, `Box.test_of_vacuum`), and a box with two vacua fails it (`Box.two_vacua`). These are statements about sums
   of powers of eigenvalues; that the Wilson partition function is such a sum is not proved here.

The reformulation in 9 by the excited weight and the limit `log 2` are already in José Cláudio da Silva Junior's notes, with sharper constants;
only the short Lean proofs are ours.

10. **`Join.curve_of_often`** (in `joint/`) Suppose that for infinitely many periods and, for each of them, infinitely many meshes, one box
   of at least 256 sites and of bounded physical length passes the test `2 log Z(L × (2L)³) - log Z((2L)⁴) ≤ 0.058`. Then along some sequence
   of periods the continuum theory has one vacuum, the lattice decay of 3 and a positive and finite mass. `Join.curve_of_box` is the version
   for every fine mesh.

The step in 10 from one box to all larger boxes is SYLforge's, and the step from there to the gap and the single vacuum is José Cláudio da Silva
Junior's (https://zenodo.org/records/25508176). His Lean code is in `joint/`, with the changes to 15 files that Lean 4.33.1 needs
(`joint/patches`). His theorem asks for the box at every fine mesh. That infinitely many meshes are enough is in Arhan Çanlı's paper and
Lean package (https://github.com/arhancanli/yang-mills-mass-gap, 23 December 2026), for a list of assumed properties of the limit; the
proof here is for OpenAI's construction. Ours is the last step, to the lattice decay and the finite mass.

11. **`Join.curve_of_step`** (in `joint/`) If the box number is bounded at one physical size, and each doubling of the box lowers it by a
   continuous function without a fixed point above `0.058`, the conclusion of 10 holds. Çanlı has a related doubling condition, in which the
   coupling changes with the box.

12. **`Clay.YangMillsExistenceAndMassGap`** (in `joint/`) The Clay problem as one Lean statement. **`Clay.clay_iff_curve`**: it is equivalent to
   existence together with the decay in 1. **`Clay.clay_of_box`**: it follows from existence and the box test of 10. `Clay.trace_sees_gauge_field` and
   `Clay.lattice_trace_law` show that lattice fields which ignore the gauge field do not meet it. `AUDIT.md` compares it with the Clay text.
13. **`Small.small_boxes_fail`** (in `joint/`) There is a length `ℓ > 0` such that, at all large periods and all fine meshes, every box of at least 256
   sites and physical size at most `ℓ` fails the test of 10. No hypothesis about the gap.
14. **`Level.level_free`, `Level.passing_size`** (in `joint/`) The box inequality at the level `0.058` and at any smaller positive level are equivalent. If it
   holds there is a size above which all boxes pass, at infinitely many periods and meshes; if it fails, it fails at every size.
15. **`Blocks.clay_of_blocks`** (in `joint/`) A second route: the Clay problem follows from existence and an inequality between variances on blocks of
   bounded physical size.
16. **`Patches.clay_of_patches`** (in `joint/`) The block inequality follows from an inequality about patches with a bounded number of blocks, averaged over the
   position of the patch (Knabe's argument for spin chains, applied to block averages). So no condition on large blocks is left.
17. **`Strong.patch_strong`, `Strong.variance_strong`** (in `joint/`) The patch inequality of 16 holds at strong coupling: for blocks with a fixed number of
   links there is a `β₀ > 0` such that it holds for `|β| ≤ β₀` on every periodic lattice, with one patch size and margin `1/2`. So the inequality can be met.
   `β₀` goes to 0 as the blocks get more links, so this says nothing about the continuum limit. Gaps at strong coupling are known: Osterwalder and
   Seiler (Ann. Phys. 110, 1978); Shen, Zhu and Zhu (Comm. Math. Phys. 400, 2023) with explicit constants.
18. **`Slab.clay_of_slabs`** (in `joint/`) In 16 the energy density, seen from outside a box, has to be bounded. It is enough to bound it seen from outside a slab
   in time, which tests fewer functions. **`Mirror.mirror`**: if a reflection preserves the measure and fixes all links that the average of `f` over a
   region depends on, the square norm of that average is the correlation of `f` with its mirror image. This is meant for a region that is half of the
   periodic box. It does not give the bound for the thin slabs that the theorem needs, and it is not yet applied to the Wilson measure in Lean.
19. **`Weight.clay_of_weighted`** (in `joint/`) In 16 and 18 the blocks of a patch may have weights that fall off towards its boundary. Sharp patches are the case of weights 0
   and 1 (`Weight.weighted_of_patch`), so the hypothesis is weaker. The loss at the boundary is much smaller: for independent links and functions of one link, patches of 38
   blocks per side are enough instead of 188 (`numerics/weights.py`). For spin chains the use of weights is due to Gosset and Mozgunov (2016). At weak coupling
   the inequality is open in this form too.
20. **`Rate.one_rate`, `Rate.rate_of_weighted`** (in `joint/`) The patch inequality alone gives exponential decay for any two functions of the links that are separated in time, in
   the `L²` norm. The rate per unit of length depends only on the block radius and the margin: not on the mesh, the coupling, the period, the group or the functions. The
   slab bound of 18 is needed only because the norm of the energy density grows without bound when the mesh goes to zero.
21. **`Half.half_time`, `Half.clay_of_gap`, `Half.gap_iff_box`** (in `joint/`) If the transfer matrix on a spatial box has a gap `m`, the box numbers satisfy
   `A(2n) ≤ 2 exp(-m n) (exp(A(n)) - 1)`. So a gap in physical units on one spatial box, and a bound on the number at half the time that is small against the gap times the time,
   give the Clay statement. The bound need not be below `0.058`. The number at half the time is at most 64 times an ordinary box number (`sixty_four`), and the condition is
   equivalent to the box inequality. It is open at weak coupling.
22. **`Bridge.gap_of_variance`, `Bridge.clay_of_long`** (in `joint/`) The patch inequality gives a gap. If it holds on lattices with fixed sides in space and infinitely many lengths in time, every
   excited eigenvalue of the transfer matrix is below the top one by a factor per block that depends only on the block radius and the margin. With a bound on one box number, and existence,
   this gives the Clay statement, without the slab bound of 18. The patch inequality and the bound on the number are open at weak coupling.
23. **`Rows.gap_of_rows`, `Rows.clay_of_rows`, `Damp.lost`** (in `joint/`) In 22 a block may be a whole slab in time, because the box in space has a bounded physical size. Then the blocks stand in
   single file on a circle and not on a four-dimensional grid. The variance inequality for boxes gives the one for these rows, with the constant times the number of boxes in a row (`rows_of_boxes`).
   With averages that are mixed in only partly, the box needs about 6e3 blocks in the length `n` at least, instead of 1.5e14. The inequality for rows is open at weak coupling.

24. **`Maze.maze`** (in `joint/`) The converse of 23 fails for transfer matrices in general. For every window length `N` and every `ε > 0` there is a symmetric positive random walk on a finite set whose
    eigenvalues other than the top one are at most `ε`, and on every long circle a function for which the variance inequality over windows of length `N` fails with every constant. So a gap alone does not give the
    inequality. The walk is not a gauge theory, and its steps are not strictly positive.

25. **`Wall.rows_of_gap`, `Wall.rows_exist`** (in `joint/`) For lattice gauge fields the converse of 23 holds for long blocks. If every excited eigenvalue of the transfer matrix is at most `exp(-κ)` times the top one, the
    variance inequality for rows holds with the constant 4 for every block length `D` with `4 E + 4 ≤ κ (D - 2)`. Here `E` is the range of the energy of one time step, `β` times twice the number of its
    plaquettes. So on each fixed box in space it holds for some `D`. This `D` is not bounded in physical units when the mesh goes to zero, so the open problem is not settled.

26. **`Exchange.mean_cost`, `Exchange.test_of_worst`** (in `joint/`) Take two strips of `N` time steps and exchange their right ends. The relative change of the weight, squared and averaged over all ends, is exactly
    `2 (1 - exp(-A))` with the number `A = 2 log Z(2N) - log Z(4N)` of the box test. The proof of 25 needs the change to be small for all ends at once, and then `A ≤ 0.033`, below the level `0.058`. So that
    way to the inequality for rows is at least as hard as the box test, and the growing block length in 25 is the price of the worst ends. Neither bound is proved at weak coupling.

27. **`Twist.twist_bound`, `Twist.center_free`** (in `joint/`) Close the lattice in time with a symmetry of the slices, for example with all links through a plane multiplied by an element of the center. The partition
    function changes by a factor of at least `2 exp(-A) - 1`, with the number `A` of the box test. At the level `0.058` at least `0.884` is left. So a box that passes the test is one in which a center twist is almost free. That
    this happens in SU(2) at weak coupling was claimed by Tomboulis (arXiv:0707.2179); Ito and Seiler (arXiv:0803.3019) describe gaps in the proof. So the box test is at least as hard as this open step.
28. **`Ladder.ladder_sum`, `Ladder.rows_of_scales`** (in `joint/`) A way to the inequality for rows that does not use the worst ends. If the functions of the field split into scales, with constants `a < b` for the slowest
    scale and for the others, and with relative couplings `ε_j`, the constant becomes at least `a (1 - b/(b-a) Σ ε_j²)`, for any number of scales. The splitting and the bound on the sum are hypotheses and are not proved for a gauge field.
    In a small spin model the coupling is proportional to the interaction (`numerics/ladder.py`).
29. **`Stairs.var_sum`, `Stairs.rows_of_stairs`** (in `joint/`) The splitting itself can be built: for any growing chain of sets of links, what each set adds to the last one gives orthogonal parts of a function of the gauge field, and the
    variances add. If each part has the constant `a` and the matrix of couplings between the parts has a weighted row sum `ρ < 1`, the inequality for rows holds with the constant `1/(a (1 - ρ))`, for any number of scales. The sum of all couplings
    does not enter. The constant `a` and the bound on `ρ` are hypotheses. In a free field (`numerics/staircase.py`) averages over cells keep `ρ < 1` on the lattices tried, and values on sublattices do not.
30. **`Surface.toll_sq`, `Surface.surface`, `Surface.surface_untwisted`** (in `joint/`) Let `z` be an element of the center with `z z = 1`, such as `-1` in SU(2), and `D(t,r)` the cost `Z - Z_z` of a twist in a plane with sides `t`, `r`, for fixed sides across the plane.
    Twice a side squares the cost: `D(2t,r) ≤ D(t,r)²/2` for even `t`. So after `k` doublings of both sides of a square of side `T` the cost relative to the box is at most `2 q^(4^k)`, where `q` is read from boxes with sides `T` and `2T`. This is an
    area law if `q < 1`. It is enough that `Z(T,T)² Z(2T,T) < 2 Z(2T,2T)`, which needs no twisted box. The sides across the plane are fixed, and nothing is said here about how the rate depends on them. See 31.
31. **`FullWidth.full_width`** (in `joint/`) The width does not matter if the box test holds once. Suppose `2 log Z - log Z' ≤ 0.058` at one size `L ≥ 256`, where `Z` has the sides `L, 2L, 2L, 2L` and `Z'` has all sides `2L`. Put `N = 2400 L`. In a plane square of side
    `T = 2^k N`, `k ≥ 1`, and for every cross-section `m C` by `n C` with `C = 4^k N`, a center twist `z` with `z z = 1` leaves at least the share `exp(-m n 10^(-(T/N)²))` of the partition function. So its cost per area of the cross-section obeys an area law with the
    rate `log 10 / (2400 L)²`, which does not depend on `m` and `n`. The box test, which gives the mass gap, therefore also gives confinement in this sense. The test itself is not proved at weak coupling.
32. **`Lasso.loop_twist`, `Lasso.lasso`** (in `joint/`) The same for Wilson loops. Suppose the gauge group contains `-1`, as SU(2) does. Take a torus with sides `T`, `T` in the plane of the loop and a loop with sides `a = T/2^(i+1)`, `b = T/2^(j+1)`. Let `W` be the mean of the real part of the trace
    around the loop, divided by the dimension `d`. Then `|W|^(2^(i+j+2)) ≤ d^(2^(j+2)) · 2 (1 - Z_z/Z)` for the twist `z = -1`, at every coupling. An inequality of this form is due to Tomboulis and Yaffe (1985); here it is proved in Lean. With the box test at one size `L ≥ 256` and the boxes of 31 this gives `|W| ≤ d^(2a/T) (2 m n)^(ab/T²) 10^(-ab/N²)`, `N = 2400 L`. So the Wilson loop has an
    area law with a rate that does not depend on the size of the box. The sides of the loop are the side of the box divided by powers of two, and the box test is a hypothesis.
33. **`Horizon.horizon`** (in `joint/`) Where the box test can hold. For a gauge group that contains `-1`, and for every bound `M`, the box test fails at all sizes `256 ≤ L ≤ M` once `β` is large. On a fixed torus a field at large `β` is almost flat, so `W` is near 1, and by 32 the box test would make it
    small. So a size at which the test holds must grow without a bound at weak coupling, and no computation in a box with a fixed number of sites can settle it. This does not speak against the mass gap: the size is expected to grow with the correlation length.
34. **`Climb.step`, `Climb.climb`, `Climb.climb_rate`** (in `joint/`) A step from one coupling to the next. Let `J(β, L)` be the mean total action in the box with four sides `2L`, less twice that in its half. This is the derivative of the box test number in `β` (`Climb.num_deriv`). If the test holds at `β₀` and `L`, and `J ≤ C` at the
    size `2400 L` as long as the test holds there, then it holds at this size up to `β₀ + 0.057/C`. At `β = 0` it holds. So if `J` is bounded at all sizes where the test holds, for `β` in each bounded range, the box test holds at some size for **every** `β`. With one `C` for all `β` the size is at most
    `256 · 2400^⌈Cβ/0.057⌉`. The bound on `J` is a hypothesis. In `numerics/climb.py`: in two dimensions `J` stays bounded for SU(2) and grows like `L` for the Ising model at its transition (both exact); for SU(2) in four dimensions an estimate from published string tensions gives `J` between 1.4 and 2.0.
35. **`Scale.drop`** (in `joint/`) What convexity gives for the jump, for every gauge group and every `β`: `J(β,L) ≤ A(β,L)/h + 2 (E(β-h) - E(β))` for `0 < h ≤ β`, where `E` is the mean total action of the half box. With a bounded specific heat this is of order `L²`, not a constant. Arguments of this kind hold for
    models with a transition too, so these two properties alone cannot give the bound in 34.
36. **`Scale.true_scale`, `Scale.bounded_size`, `TrueScale.clay_of_jump`** (in `joint/`) The climb at the right rate, and the link to the Clay problem. Let `A` be the box test number and `l = log(1/A)`. Suppose `J ≤ r(β) A (l + c √l)` at all sizes where the test holds, and let `R' = r`. Then the test holds at a size
    `L(β)` with `L(β) exp(-R(β))` bounded. So if the lattice spacing is at most a constant times `exp(-R(β))`, the physical size is bounded, and with existence this gives the Clay problem. Both conditions are open. The factor `l + c √l` is what a gas of particles gives: an estimate for SU(2) in four dimensions
    needs `c ≤ 4.4` with `r = d log(1/a)/dβ` (`numerics/climb.py`).
37. **`SpeedLock.speed_lock`** (in `joint/`) The rate in 36 is forced. Let `b` be the one-loop coefficient in OpenAI's existence theorem. If the theory exists, the bound for the jump is false when `r` is eventually below `1/(2b)` by a fixed amount (`no_slow_jump`), and the condition on the lattice spacing is false when `r` is
    eventually above `1/(2b)` by a fixed amount (`no_fast_spacing`). So if both conditions in 36 hold and `r` has a limit, the limit is `1/(2b)`.
38. **`Handoff.handoff`, `Handoff.handoff_one_loop`, `Handoff.clay_of_handoff`** (in `joint/`) The condition on the lattice spacing in 36 can be replaced by a comparison of meshes at a fixed physical size `y ≥ 1`: for every fine enough mesh `a`, at infinitely many periods and infinitely many finer meshes, the box test number at the finer mesh is at most the number at mesh `a`
    plus `K a^κ y^q`. If the rate `r` in the bound for the jump tends to `1/(2b)`, any `κ > 0` and any `q` are enough, and with existence this gives the Clay problem. The comparison concerns short distances, the bound for the jump concerns the lattice theory. Both are open.
39. **`Erosion.erosion`, `Erosion.one_box`, `Erosion.clay_of_erosion`** (in `joint/`) A bound for the jump without the logarithms and without a constant `c`. Let `A(t)` be the number of a box with length `t` and three sides `2S`, and suppose `∂A(t+1)/∂β ≤ r(β) (t+1) (A(t) - A(t+1))` for `256 ≤ t < S`, in boxes with `A(S) ≤ ε`, for one fixed `ε > 0`: the change with the coupling is at most `r` times
    the loss per unit of relative length. Let `R' = r`, and let the test hold at `b₀` and the size `L₀`. Then it holds at `β` at a size of the order `L₀ e^Δ (1 + Δ + log((1 + β)/ε))` with `Δ = R(β) - R(b₀)`. With the comparison of meshes in 38 and `r → 1/(2b)` this gives the Clay problem. Also, if one size passes the test at **one** mesh, at all periods,
    and the error of the comparison with that mesh is at most 0.05, a box of bounded physical size passes at all finer meshes (`one_box`). The length inequality is open. For free massive particles it is true with `r = |d log m/dβ|`. In two dimensions the rate that it needs stays below `1/β` for SU(2) and grows without a bound at the transition of the Ising model (`numerics/length.py`, calculated). The restriction to `A(S) ≤ ε` matters: an estimate for SU(2) in four dimensions (`numerics/length_gas.py`) needs 1.2 times the one-loop rate in boxes near the threshold, where a flux string wraps around the box, and less than the one-loop rate in larger boxes.
    A simulation of very small boxes (`numerics/length_mc.py`, sides 4) needs at most `2.1 ± 0.5`, where `d log(1/a)/dβ` is about 2.4.
40. **`Erosion.matched`, `Erosion.levels`, `Erosion.clay_of_levels`** (in `joint/`) The same step without a derivative. Let `E` be the energies of a box above its vacuum. If those at `b₁` can be matched one to one with those at `b₀` so that none is below `δ` times its partner, the box of length `n` at `b₁` has at most twice the number of the box of length `δ n` at `b₀`. So if this holds with
    `δ = exp(-(R(b₁) - R(b₀)))` in boxes with sides at least `4096/δ`, the box test passes as in 39. The matching contains the statement that the gap of the box itself falls at most at this rate. It is open.
41. **`Erosion.relay`** (in `joint/`) The comparison of meshes in 38 follows from a comparison of each mesh with the **next** one only, `A_{N+1}(y) ≤ A_N(y) + K a^κ y^q` for infinitely many periods, with `K/(1 - 2^(-κ))` in place of `K`. One refinement is what one step of a block argument treats. It is open.
42. **`Averages.gibbs`, `Averages.averages`** (in `joint/`) What one refinement needs is a statement about **averages**. Write the box at one mesh and at the next with two positive weights `exp f`, `exp g` on one space, as a block step does, and the same for the half box. If the mean of `g - f` per cell is at most `c + η` in the half box under the new weight, and at least `c - η` in the full box under the old weight, the
    number grows by at most `4 η` times the number of cells of the half box. The constant `c` has no effect, and no bound at each configuration is asked for. In two dimensions, where a block step is exact, the bound holds in all cases tried, and in the larger boxes `η` falls by about `2^8` when the mesh is halved (`numerics/step2d.py`, calculated).
43. **`Erosion.tally`, `Erosion.clay_of_tally`** (in `joint/`) The Clay problem without any law for the change of the energies with `β`, and without a power of the mesh. Fix **one** physical size `y`. Suppose that at one mesh, for infinitely many periods, the box of this size has a number of at most 0.008, and that from this mesh on the changes `η_M` of 42 in the box of this one size satisfy `32 y^4 Σ η_M ≤ 0.05`.
    With existence, for every simple gauge group, this gives the Clay problem. Both conditions are open.
44. **`Template.blocked_total`, `Template.weights`, `Template.same_view`** (in `joint/`) A block step works for **every box shape**, so for the half box too. A block rule reads the field around a coarse site on the infinite lattice, chooses among finitely many cases and adds noise. The same list of rules, applied in a box with any four sides, gives a weight on the coarse box. Its integral is exactly the partition function
    of the fine box, and it lies between two positive constants, so its logarithm exists. If a field of the half box is repeated in the full box, both give the rule the same field to read. OpenAI's existence proof states its block step for four equal sides; its rule has this form (compared by reading, not in Lean).
45. **`Erosion.refined_of_blocks`, `Erosion.clay_of_mould`** (in `joint/`) The conditions in 43 with block steps. All objects are now explicit: the effective action on the lattice of unit side, in the half box and the full box, at each mesh and at the next. What is open is the size of its mean change, and one passing box.
46. **`Averages.counterweight`, `Averages.counterweight_local`** (in `joint/`) What is the same in both boxes cancels exactly. Move from the old action to the new one in a straight line, in the half box and the full box together. The number grows by at most the largest value of `2 ⟨g - f⟩_half - ⟨H - F⟩_full` on the line, with both means at the **same** point. If the change is a sum of one local term over the cells, only the difference of its mean between the two boxes counts.
    That this difference is small is not proved.
47. **`Erosion.settling`, `Erosion.settled_box`, `Erosion.clay_of_settled`** (in `joint/`) **No rate is needed.** Suppose that the blocked weights in one box of whole physical size `Y` and in its half converge as the mesh goes to zero, after division by `exp(c_N · cells)` with the same `c_N` in both. Then the box number converges, the constants drop out, and one inequality for the limit is enough: the number of the limit is below 0.058.
    With existence, for every simple gauge group, this gives the Clay problem. Both conditions are open. For a free field in four dimensions the number converges; at `Y = 3` it is near 0.0495 with mass 2 and near 5.17 with mass 0.01 (`numerics/free4d.py`, calculated).
48. **`Cube.square_up`, `Cube.cube_decay`, `Cube.cube_iff_box`** (in `joint/`) **The half box is not needed.** Cut the large box in all four directions instead of one. No cut is negative, so the box test number is at most `16 log Z(L) - log Z(2L)`, where both boxes are cubes, with all four sides equal. Nothing is lost: if a box of size `L` passes, the number of the cubes is at most `30 exp(-S/(100 L))` at all sizes `S ≥ 2L`.
    So the box inequality and the same inequality for cubes are equivalent. The number of the cubes is at most 16 times what the logarithm of `Z` of one cube has above that of a larger cube, per equal number of cells (`Cube.surplus`).
49. **`Cube.settled_cubes`, `Cube.clay_of_cubes`** (in `joint/`) Theorem 47 with two cubes, each on its own: own block rules, own constant per cell `c_N` and `c'_N`, and meshes along a subsequence. The constants need not agree. It is enough that `16 Y^4 (c_N - c'_N) ≤ δ` in the end and that the number of the limits plus `δ` is below 0.058. With existence this gives the Clay problem. The convergence, the bound `δ` and the inequality are open.
50. **`Cube.cube_deriv`, `Cube.ledger_le`, `Cube.ledger`** (in `joint/`) The number of the cubes is zero at `β = 0`, and its derivative in `β` is the excess: the mean total action of the cube `2L` less 16 times that of the cube `L`, for an equal number of cells. So the number is the integral of the excess, and it can be measured. In a simulation with `L = 2, 3, 4` (`numerics/cubes_mc.py`, evidence, not proof) the number for U(1) above its transition
    is the same for `L = 3` and `L = 4` (81.0 ± 1.2 and 80.8 ± 3.2 at `β = 1.5`). For SU(2) it falls with the size (69.7 ± 0.2, 52.4 ± 0.9 and 40.0 ± 2.4 at `β = 2.4`). All of these are far above 0.058, and the boxes are far below 256.
51. **`Cube.decoy`** (in `joint/`) What is not enough. The symmetry of the sides and the spectral form in every direction, which are all that the box test uses, are met by a function `Z` whose number never passes, at any size. A proof that the cubes pass must use more about the gauge field, and it must fail for U(1).
52. **`Seam.latch`, `Seam.clutch`, `Seam.yoked`** (in `joint/`) Two boxes with the same bare coupling stay together. Take the cubes with sides `Y` and `2Y` and go from the finest mesh down to unit mesh, one block step at a time. Suppose that one step stretches distances by at most `1 + l`, where the sum of the `l` is bounded, and that the steps of the two cubes differ by at most `K exp(-κ Y n)` at the mesh `1/n`, because only what wraps around can
    tell them apart. Then at every mesh the two states, and so the two couplings, differ by at most a constant times `exp(-κ Y n)`. The bounds are only needed near the states of the first cube: the second cannot leave this region. In `yoked` the stretch comes from a contraction estimate of the form that the source of the existence proof has as an abstract module.
53. **`Seam.seam`, `Seam.toll`** (in `joint/`) Under the same hypotheses the constants per cell, which add up over all meshes with the weight `n^4`, differ so little that the cost `16 Y^4 (c - c')` of 49 is at most a constant times `exp(-κ Y / 2)`, for every number of meshes. So for large `Y` the bound `δ` in 49 can be as small as needed. That one step of the gauge field has these properties is **not proved**. For a free field one step has the
    exponential law in a numerical test (`numerics/seam.py`).
54. **`Cube.flat_passes`, `Cube.rigid_iff`** (in `joint/`) The number of the cubes is never negative, so among its first `N(L)/ε` doublings there is a flat one, which lowers it by at most `ε`. If flat doublings only start from passing cubes, a cube passes. For the Clay problem this is equivalent to the cube inequality. So what is open can be said as: **the number has no resting place above 0.058**. In the simulation of 50 the number for U(1) rests near 81.
55. **`Layers.squares`, `Frozen.symSpec`** (in `joint/`) One real block step of the gauge field. The rule takes the product of two fine links as a coarse link, with a noise of price `γ (1 - Re tr v / d)`. Freeze the coarse field at the identity. The partition function of the fine field that remains is symmetric in the sides and a sum of powers of nonnegative numbers in every direction, for every gauge group, `β` and `γ`. The kernel of two fine time steps is
    symmetric by a reflection, and two such layers make a square. So all theorems about the Wilson box hold for this step too.
56. **`Frozen.step_cost`, `Frozen.constant_local`** (in `joint/`) The constant per site `v_n` of this step on `n^4` coarse sites is the logarithm of the blocked weight at the identity, per site. The cost `16 n^4 (v_n - v_2n)` is **exactly** the number of the frozen cubes. If **one** frozen box of finite size passes the box test, with side `L ≥ 256`, then `0 ≤ 16 n^4 (v_n - v_2n) ≤ 30 exp(-n / (200 L))` for all even `n ≥ 4 L`. This is what 53 asks of the constant of a step at
    equal states, for the first step. The proof works for U(1) too, as it should: one step is local in both theories, and this is not where they differ.
57. **`Frozen.idle`, `Frozen.idle_local`** (in `joint/`) At strong coupling the frozen box passes without a hypothesis. At `β = 0` its number is zero, and it is continuous. So for every price `γ` that is continuous in `β` the bound in 56 holds with `L = 256` in an interval around `β = 0`. At weak coupling see 60. In the limit `β → ∞` with `γ = g β` the number is below 0.058 from 10 coarse sites on
    (`numerics/frozen_limit.py`, calculated, not proved). Simulations at `β` from 1 to 40 agree with a fast fall (`numerics/frozen_mc.py`).
58. **`Tree.hold`, `Tree.frozen_fixed`** (in `joint/`) The Holding Lemma. In the frozen step a tree of links inside each block of `2^4` sites can be set to 1 without changing the integral. Then the plaquettes and the coarse links control every fine link: the sum of the squared distances from 1 is at most 766 times the sum for the plaquettes and the coarse links. The number 766 does not depend on the box.
59. **`Form.gauss_small`** (in `joint/`) The Short Walk Theorem. The quadratic form of the frozen step at weak coupling lies between two positive constants for every box. Its operator moves by at most two sites. So the traces of its low powers on a torus of twice the length are exactly twice as large, and the box number of the Gaussian integral is at most `const · L^4 · ρ^(2L)` with an explicit `ρ < 1`.
60. **`Deep.deep`, `Weak.weak_pass`, `Weak.weak_local`** (in `joint/`) **One frozen block step of SU(2) is local at weak coupling, with no hypothesis.** When `β → ∞` with `γ = g β`, the number of a frozen box of SU(2) tends to the Gaussian number in 59. So for every `g > 0` there are one size `L ≥ 256` and one `β₀` such that the frozen box passes for **all** `β ≥ β₀`, and the bound in 56 holds with this `L` for all of them.
    `L` is large and `β₀` is not explicit. This is about one step at the coarse field 1. It is not the mass gap, and the same should hold for U(1), which has none.
61. **`Weak.one_gear`** (in `joint/`) The One Gear Theorem. Small `β` is settled by 57 and large `β` by 60, so a closed interval is left. If each `β > 0` has **some** size at which the frozen box of SU(2) is below 0.058, then one size bounds them all, and this step is local with one rate for all `β ≥ 0`. That each `β` in the middle has such a size is **not proved**.
62. **`Form.en_up`, `Deep.energy`, `Form.aloof`** (in `joint/`) The coarse field may move. At weak coupling a coarse link of a block step moves by about `β^(-1/2)`. For a field `V` of SU(2) that leaves 1 in the direction `v` at this speed, the blocked weight divided by its value at 1 tends to `exp(-E(v)/2)`, with an explicit quadratic form `E`. Two fields whose times differ by more than `k + 1` do **not interact**:
    their energies add up to an error of at most `const · ρ^k` times the sizes of the fields. The constant and `ρ < 1` are the same for every box.
63. **`Deep.drift`, `Weak.drift_pass`** (in `joint/`) The Drift Theorem. The limit of the number of a box does not depend on the coarse field, because the energy of a field doubles exactly when the field is repeated. For every `g > 0` there is one size `L ≥ 256` such that for **every** `R` there is a `β₀`: for all `β ≥ β₀` and all coarse fields of SU(2) with `β (1 - Re tr V / 2) ≤ R` on each link, the number of the box is at most 0.058 in absolute value.
    `L` does not depend on `R`. This is the first step only, for a fixed box. It is not a bound for large coarse fields, and it does not give a mass gap.

The theorems use the axioms `propext`, `Classical.choice` and `Quot.sound` only. See `YMGap/Check.lean`.

## Not proved

- The decay itself, for any gauge group. **So the mass gap remains open.** The box test in 10, the step in 11 and the
  block inequality in 15, the patch inequality in 16, 22 and 23, the slab bound in 18 the bound on the box number in 22 and the bounds on the jump in 34 and 36, the comparison of meshes in 38 the length inequality in 39, the matching in 40, the single refinement in 41 and the two conditions in 43 and 45, the convergence and the inequalities in 47 to 49, the properties of one step in 52 and 53, and the condition on flat doublings in 54 are not proved at weak coupling. Of 53, a part is proved there, for the first step of SU(2): at the coarse field 1 in 60, and for coarse fields of size `β^(-1/2)` in 62 and 63.
- The existence of the theory. The theorems take the parts of OpenAI's existence theorem that they need as hypotheses: `Reconstructed`,
  `TraceTest`, `StressWardLaws`, `Phases`, and for the lattice `FixedPointReturns` and `Pointwise`. All are stated in `jointExistence` there.
  That proof is not rebuilt here.

## The files

| File | Content |
|---|---|
| `Definitions`, `FiniteVolume` | OpenAI's definitions, text unchanged inside a namespace `OpenAI`, and three short names at the end of the first |
| `Labels` to `JointBound` | Labels, kernels, Fourier–Laplace transforms and bounds for the analytic continuation |
| `MeanZero` | Decay of correlations with a gapped field of mean zero |
| `WardDecay`, `Window`, `Conservation`, `LimitIdentity` | The Ward identity in real time and the translation charge |
| `SpatialDecayGap`, `FullGap`, `StressGap`, `FromStress` | A gap for the stress tensor gives a gap for the whole theory |
| `TwoPoint`, `StressDecay`, `Converse` | The gap and the decay of the stress tensor |
| `Line`, `Energy` | One field on one line; Lorentz boosts of the energy density; theorem 1 |
| `Vacua`, `Lattice` | The average over vacua; theorems 3 and 4 |
| `Sparse` | Infinitely many times are enough; theorems 5 and 6 |
| `FiniteMass` | Theorem 7 |
| `Box` | Theorems 8 and 9 |
| `Check` | The statements and their axioms |

## Build

    lake exe cache get
    lake build
    lake env python joint/build.py OUTPUT_DIR     # theorems 10 to 63, 317 modules

## Credit

`YMGap/Definitions.lean` and `YMGap/FiniteVolume.lean` contain text from OpenAI-YM-20261104, Apache License 2.0. Licence and notice are in
`third_party/`. `joint/src` contains their definition files as they are, and José Cláudio da Silva Junior's bridge, MIT License, also in
`third_party/`. The existence of the theory is their result. Related work on the gap is cited in the paper.

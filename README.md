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

The theorems use the axioms `propext`, `Classical.choice` and `Quot.sound` only. See `YMGap/Check.lean`.

## Not proved

- The decay itself, for any gauge group. **So the mass gap remains open.**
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
| `Check` | The statements and their axioms |

## Build

    lake exe cache get
    lake build

## Credit

`YMGap/Definitions.lean` and `YMGap/FiniteVolume.lean` contain text from OpenAI-YM-20261104, Apache License 2.0. Licence and notice are in
`third_party/`. The existence of the theory is their result. Related work on the gap is cited in the paper.

# Rigorous analysis of giant magnetic vortex strings

[![Build and audit](https://github.com/ovidiuavadanei1997/Lean-Formalizations/actions/workflows/giant-vortices-build.yml/badge.svg)](https://github.com/ovidiuavadanei1997/Lean-Formalizations/actions/workflows/giant-vortices-build.yml)
[![Comparator and kernels](https://github.com/ovidiuavadanei1997/Lean-Formalizations/actions/workflows/giant-vortices-comparator.yml/badge.svg)](https://github.com/ovidiuavadanei1997/Lean-Formalizations/actions/workflows/giant-vortices-comparator.yml)

The two Linux workflows run manually from the Actions tab of Lean-Formalizations. Run both on the same commit. The project directory is `Giant magnetic vortices`.

This Lean 4 library proves the 53 numbered results of [Ovidiu Avadanei and Wilhelm Schlag, *Rigorous analysis of giant magnetic vortex strings*](https://arxiv.org/abs/2609.19411), with the conventions recorded below. The [theorem index](THEOREMS.md) links each result to its complete Lean statement and proof.

For every radial minimizer of winding number $n$ and coupling $0 \lt \beta \lt 4$, the magnetic radius and dimensionless string tension have the expansions

$$
R_n=\sqrt{2}\,\beta^{-1/4}\sqrt n-\frac{s_\beta}{2\beta}+O(n^{-1/2}),
\qquad
\mathcal T_n=\sqrt\beta\,n+\sqrt{2}\,s_\beta\,\beta^{-1/4}\sqrt n+O(1).
$$

[Theorem 1.1](GiantVortex/Frozen/MainAsymptoticsV1.lean) makes both estimates uniform on compact coupling intervals. Here $s_\beta$ is the renormalized energy of the normalized planar interface. At critical coupling $s_1=0$ and the tension equals $n$ for every positive winding number.

[Theorem 1.2](GiantVortex/Frozen/AsymptoticShapeV1.lean) fixes the coupling. On every fixed interval centered at the magnetic radius, the profiles converge in $H^2$ with error $O(1/R_n)$. The theorem also gives level positions and widths, matching in the Gaussian core overlap, exponential comparison on the superconducting side and the leading interface tails.

## What Palomar compares

[Challenge.lean](Challenge.lean) states six theorems using only Mathlib imports. [Solution.lean](Solution.lean) exports their proofs from this repository. [comparator.json](comparator.json) selects them together for one proposed entry. The names below are in the namespace `GiantVortex`.

| Declaration | Mathematical content |
|---|---|
| `main_asymptotics` | Theorem 1.1, including both critical-coupling identities |
| `asymptotic_shape` | Theorem 1.2, including both ends and the shared Gaussian amplitude |
| `radial_minimizer_exists` | Proposition 2.1 gives attainment for all positive couplings and degrees and the equations, regularity, signs and asymptotics of every minimizer |
| `radialMagneticRadius_existsUnique` | The quadratic term at the origin identifies exactly one positive radius for the degrees at least two used in the asymptotics |
| `interface_exists_unique` | Theorem 3.3 gives the unique affinely normalized interface, its signs and its first integral |
| `PlanarEnergyLimits.surface_limit_well_defined` | Subtracting the bulk term from the truncated interface energy gives a unique finite limit |

Four targets are numbered results. The two additional uniqueness targets support their definitions. All eight mathematical definitions have explicit bodies. In particular, each selection by classical choice uses an existence result in the comparison. The empty `definition_names` list leaves all definition bodies subject to comparison.

The proof library defines these objects in separate modules. In the single Challenge file, the `run_cmd` lines clear only Lean's transient cache of generated proof names at definition boundaries. One local instance priority selects the existing normed-field construction used for the interface equations. This reproduces the same elaborated terms. All auxiliary proofs remain subject to kernel checking.

The six `by sorry` bodies are intentional and confined to the independent Challenge. The proof library and Solution have no admitted proofs. They never import Challenge. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The library also proves the transition theorem cited in the paper. Neither it nor minimizer existence needs a literature axiom.

## Build and verify

Use [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. Run the following in the project directory. [lean-toolchain](lean-toolchain) selects Lean 4.35.0. [lake-manifest.json](lake-manifest.json) pins Mathlib at [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and the other eight packages.

```sh
lake exe cache get
lake build
lake build Challenge
python3 scripts/audit.py
```

The cache command is optional and saves compiling dependencies. Keep the committed manifest. The ordinary build excludes the independent Challenge. Its separate build should report six intentional proof omissions.

The [audit script](scripts/audit.py) checks the source inventory against the snapshot digests, then runs [Statements.lean](verification/Statements.lean). The probe applies 66 theorems at their full types and checks the axioms of 185 declarations, including all 53 numbered statements, their implementations, the eight definitions used here and four additional proofs. A separate [threshold test](verification/Threshold.lean) proves three facts about the exponent range in Lemma 4.3, bringing the total to 188 axiom checks. Digest checks detect local changes relative to this release. They do not authenticate a publisher or establish mathematical correspondence.

On Linux with bubblewrap installed and user namespaces enabled, run the sandboxed comparison from the same directory.

```sh
lake comparator --config comparator.json
```

The registry runs its own protected comparison and independent kernel checks on the submitted commit. A local build or source audit alone does not establish Palomar registration.

## Errata and deviations

The [reader's guide](docs/ERRATA-AND-DEVIATIONS.md) groups **8 corrections and 10 conventions or proof differences** for the vortex manuscript. The [source record](verification/results.json) identifies the author-supplied TeX by digest. It includes the absolute-convergence restriction in Definition 8.3. Lemma 4.3 fixes the exponent before choosing the threshold. In Lemma 10.5 the two derivative traces at the kernel diagonal are distinct. Neither main conclusion changes.

## Credit and citation

Ovidiu-Neculai Avadanei and Wilhelm Schlag are the formalizers and responsible maintainers. OpenAI Codex assisted extensively with implementation, debugging, review and packaging. Ovidiu-Neculai Avadanei directed the mathematical work and reviewed the translations. See [formalization.yaml](formalization.yaml) for provenance and review limits and [NOTICE](NOTICE) for the generic analytic adaptations.

When citing this work, cite the [paper](https://arxiv.org/abs/2609.19411) by Ovidiu Avadanei and Wilhelm Schlag, and identify the Lean repository and exact commit used. The software license is [Apache-2.0](LICENSE). The mathematical manuscript is a separate work and is not distributed here.

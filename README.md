# When can matroid representations be combined freely?

**Pauli Rikula · 31 December 2026**

[Paper](publication/matroid-compatibility.pdf) · [Publication files](publication/) · [Claim map](CLAIMS.md) · [Local replay record](checks/RESULTS.md)

Suppose two representations of complementary minors can each be extended to a representation of a given matroid. Can we extend both at once? The paper reduces this to an intersection of sets computed separately on the two sides. The application concerns which stages of a Euclidean lattice filtration are determined by coordinate measurements.

## What is checked

The Lean library proves a simultaneous block-rank reduction, a dual pairing identity, a finite incidence count and a criterion for free combination in an abstract model of mixed ranks. It also checks the point allocation rule, supporting counting inequalities and consequences of attained real extrema.

Section 17 and [CLAIMS.md](CLAIMS.md) give the precise boundary of the formalization. The paper supplies the interpretation of the model for labeled matroids, the full sharp projective-line theorem, the smaller-minor theorem and the geometric and information arguments.

## Reproduce the checks

Use Git, Bash and Elan with the toolchain selected by [lean-toolchain](lean-toolchain). Run from the project root. Internet access is needed for the initial download of the pinned dependencies. The Mathlib cache command saves compilation time.

```bash
lake exe cache get $(grep -h '^public import Mathlib' MatroidCompatibility/*.lean | awk '{print $3}' | sort -u)
bash replay.sh
```

The cache is optional. The root Lake target imports every proof module. The script runs the build, audits theorem dependencies, replays the compiled project with Lean's kernel checker and compares both module lists with the sources. The checker uses one worker to limit peak memory. Dependencies and compiled output are excluded from the archive.

For certXiv use the [public repository root](https://github.com/kummahiih/matroid-representation-compatibility-lean). The archive is for preservation. A local pass does not assign a publication tier.

## Provenance

The build configuration, module audit and replay script adapt the [preceding verification project](https://github.com/kummahiih/forced-lattice-stages-lean/tree/57675583b875d6be735c2c3f347bbbd4e79bc1c6). This project has its own proofs and needs no checkout of that project. The [MIT license](LICENSE) includes the original copyright notice.

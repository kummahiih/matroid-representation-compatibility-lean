# Local verification record

31 December 2026, Linux x86-64. The command `bash replay.sh` completed successfully in the root of the pinned Lean project.

| Check | Result |
| --- | --- |
| Lean | 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Lake build | Passed with warnings treated as errors for the project |
| Imported modules | All 10 project modules, including the root |
| Axiom audit | 132 theorem declarations including generated theorems |
| Dependencies found | Only `propext`, `Classical.choice` and `Quot.sound` |
| Lean kernel checker | Replayed all 10 project modules |
| Named claims | All 18 declaration names in the edition 1 array resolve in the built library |

Counts are declarations in the imported modules. A generated theorem is included in the count even if it is not an independent mathematical assertion. The audit script is a separate driver with no paper results.

| Module under MatroidCompatibility | Theorem declarations |
| --- | ---: |
| Bases | 40 |
| Block | 14 |
| Boundary | 15 |
| Bounds | 8 |
| Coefficients | 5 |
| Combined | 11 |
| Exposure | 6 |
| Gaps | 13 |
| Pairing | 20 |
| Root | 0 |

The kernel checker uses one worker. This record concerns local runs. The publication service performs its own replay. See the [claim map](../CLAIMS.md) for what the formal statements establish.

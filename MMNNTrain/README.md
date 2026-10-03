# Source groups

| Group | Purpose | Modules |
| --- | --- | ---: |
| [Paper](Paper/README.md) | Paper-facing exact-kick, regularity, renewal and main theorem | 26 |
| Model | Network/loss/target definitions, calculus and model-coupled analysis/operators | 174 |
| Dynamics | Deterministic descent, stopped paths, schedules and conditional interfaces | 56 |
| Initialization | Actual initialization fields, conditioning, compression, entry and tails | 1,382 |
| [Scaffold](Scaffold/README.md) | Independently reusable mathematical helpers | 57 |

Each of the 47 subject folders has its own README module index. See the
[project README](../README.md) for purposes and verification,
[complete ownership manifest](../docs/LEAN_MODULE_MANIFEST.json) for every move,
and [theorem index](../PAPER_THEOREM_INDEX.md) for written mathematical statements
and the corresponding Lean declarations and files.

The entry point remains `MMNNTrain.Paper.FiniteWidthFirstHitting`.

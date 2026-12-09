# Comparator Inputs for `BLS082`

This folder contains the full 12-declaration minimal-mode comparator challenge (`Challenge.lean`,
covering all 12 numbered paper results in `v1.00`), its configuration (`comparator.json`), and a
flat-overlay `lakefile.toml` designed for sandboxed `lake comparator` execution (copy
`lean/BLS082.lean`, `lean/BLS082/`, `lean/lean-toolchain`, `lean/lake-manifest.json`, and
`comparator/*` into one flat directory, then run `lake comparator` against `comparator.json`).

The standalone Mathlib-only Palomar comparator configuration (`RegistryChallenge` vs
`RegistrySolution`, 4 headline pure-Mathlib theorems) lives directly in `lean/comparator.json`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

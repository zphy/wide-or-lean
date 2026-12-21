# Wide OR in Lean

This project formalizes size and accuracy bounds for constant-depth quantum OR circuits in Lean 4. It measures circuit size by total gate arity.

Open the [lower-bound walkthrough](walkthrough.html) or the [upper-bound guide](upper.html) in a browser. The table gives the main declarations relative to the `WideOR` namespace.

| Result | Declaration | Source |
| --- | --- | --- |
| Lower bounds on coherent and Boolean error | `Qubits.lowerBound` | [Main](WideOR/Main.lean) |
| Eventual size and workspace bounds | `Qubits.superlinear` | [Main](WideOR/Main.lean) |
| Block construction | `Upper.Layers.block_result` | [Schedules](WideOR/Upper/Schedules.lean) |
| Inverse-polynomial error at every positive input length | `Upper.all_lengths` | [AllLengths](WideOR/Upper/AllLengths.lean) |
| Bell construction | `Upper.Layers.bell_result` | [Schedules](WideOR/Upper/Schedules.lean) |

## Reproduce the checks

Run these commands from the repository root with elan installed. [lean-toolchain](lean-toolchain) selects Lean 4.32.0, and [lake-manifest.json](lake-manifest.json) pins the dependencies. A fresh checkout needs network access to retrieve the dependencies. No other repository is required.

```sh
lake build
lake env lean WideOR.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v WideOR
```

The first command builds the project, including the [upper-bound checks](WideOR/Upper/Check.lean). The second prints the signatures and axiom dependencies selected in [WideOR.lean](WideOR.lean). The last replays the project declarations using Lean’s kernel and their imports.

To download just the mathlib build artifacts used here, run the following optional command before the first build. It reads module names from the Lean imports.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get $(find WideOR -name '*.lean' -exec awk '$1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}' {} + | sort -u)
```

## Upper-bound scope

The [block](WideOR/Upper/BlockPass.lean) and [Bell](WideOR/Upper/BellOperator.lean) constructions use an [exact recursive seed OR](WideOR/Upper/Recursive.lean). The [Bell composition](WideOR/Upper/Composed.lean) includes the shorter calls that compute and clear the flag and update the answer.

The error statements compare the full output state with the ideal OR output, including the initialized workspace. [Families](WideOR/Upper/Families.lean) counts the scratch registers represented in those states. [Schedules](WideOR/Upper/Schedules.lean) bounds the numerical resource budgets separately.

The formalization leaves open a polynomial-time compiler that emits native gate layers and a proof that its output implements those operators within the stated budgets. The project covers the two uniform constructions. The separate nonuniform bound is outside its scope.

## Lower-bound scope

For fixed depth, a fixed positive arity coefficient C and 0 < α ≤ 1, [`Qubits.lowerBound`](WideOR/Main.lean) gives a common threshold for all circuits of total arity at most Cn. Above the threshold the coherent error is at least 2^(−αn) and the worst-case Boolean error is at least 2^(−2αn).

[`Qubits.superlinear`](WideOR/Main.lean) shows that if either error is at most 2^(−cn) for a fixed c > 0, then both total arity and workspace eventually exceed Cn for every fixed C > 0. This includes exact OR.

The [qubit model](WideOR/Qubits.lean) treats complex state vectors as a real normed space. One-site gates come with proofs of isometry and an isometric inverse. [Fanout](WideOR/Fanout.lean) allows any number of targets. A singleton target gives CNOT.

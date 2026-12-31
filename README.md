# Infinity Starts at Four

*The Sharp Threshold for Weak Arbitrage Menus*

A trader can prepare a finite menu of strategies for each of the markets studied here. Can one number bound the size of the smallest such menu, no matter how many maturities the market has?

**Three strikes give a bound. Four remove it.** Count distinct strike prices across all maturities. On the grid below, the finite option consistency test stabilizes within two rounds for at most three strikes, and within one if the feasible mean is unique. With just **9, 17, 21 and 24** as strikes, the first empty round can be any integer `n ≥ 2`. At most three calls are quoted on any single date.

Under [Liu’s menu formula](#financial-interpretation), the smallest menu for the four-strike example at depth `n` contains exactly `n + 1` strategies. Each example is finite. The minimum menu size has no upper bound across the family.

[Lean proof entry point](FourFixedStrikes.lean) · [Three-strike example](literature/ThreeStrikes.md) · [Generated quote table](examples/three_rounds.csv) · [Numerical checks](examples/calendar.json)

## Reproduce the results

Use Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. The project pins Lean 4.20.0 and mathlib in [the Lake manifest](lake-manifest.json). The first build needs network access for dependencies. The exact checks use only the Python standard library. Linux x86-64 under WSL2 was tested.

```sh
git clone https://github.com/PrathameshK1/Four-Fixed-Strikes-.git
cd Four-Fixed-Strikes-
lake exe cache get
python3 -B -S audit/verify.py
```

The [verification script](audit/verify.py) runs `lake build`, checks the axiom reports of 20 declarations, regenerates six Lean tables in a temporary directory and checks the rational examples. It compares the exported prices with an independent calculation at 12 depths from 2 to 101. The expected final line starts with `PASS.` To check only the proofs and build the generator, run `lake build`.

### Generate your own example

```sh
.lake/build/bin/quotes 3
.lake/build/bin/quotes 9 --coarsest
```

The argument is the desired first empty round. The first command writes the [three-round example](examples/three_rounds.csv) to standard output. The stock is quoted at date zero. The remaining rows give 21 calls across 11 dates. Divide each bid and ask by `ticks_per_unit`. The strike column already gives actual prices.

In general the construction uses `5n − 4` dates and `10n − 9` calls. Each interval has width 1/4. The default export uses `44800n` ticks per unit. The coarsest exact scale for these prices is `100n` when `n ≡ 2 (mod 7)` and `700n` otherwise. The required premium precision increases with depth.

## What is proved

At each date a stock shadow price and a call settlement reference may differ within a bounded spread. The closed calibration problem initially permits mass at zero and an excess first moment. A deletion round removes each such term whose corresponding positive grid endpoint has zero mass throughout the current feasible set. All decisions use the same pre-round set. Depth counts the first round with no feasible assignment.

| Result | Main declarations |
| --- | --- |
| At most three adjusted strikes, including dates with missing quotes | [Lower.Sparse.at_most_three](lower/Sparse.lean), [Lower.Frame.stable](lower/Final.lean) |
| Closure under maxima on the three-strike grid | [Lower.stripClosure](lower/Strip.lean), [proof notes](lower/Strip.md), [settlement interpolation](lower/Interpolate.lean) |
| Depth two is attainable with three strikes | [ThreeStrikes.exact_depth](literature/ThreeStrikes.lean) |
| Four strikes at arbitrary depth, date counts, calendar order and terminal mass | [Shorter.refinement](shorter/Final.lean), [Shorter.table_depth](shorter/Table.lean), [Shorter.Export.first_empty](shorter/Export.lean) |
| Finite support and exact tick precision | [Shorter.Capped.physical_depth and uniform](shorter/Physical.lean), [Shorter.Export.grid_iff and budget_iff](shorter/Precision.lean) |

For spread bound `e`, the lower proof takes `D = 2e` and the grid `{0, D, A, B, C, A+D, B+D, C+D}` with duplicates removed. Here A, B and C are adjusted strikes, padded when necessary. This proof uses the positions of the grid nodes. It does not assert closure after arbitrary interior refinements. The [longer construction](four/Final.lean) supplies reusable results for the shorter family in [shorter/](shorter/).

### Financial interpretation

[Liu, version 3, §43, p. 134](https://doi.org/10.5281/zenodo.25650758) asks for the smallest sufficient number of fixed strikes. The proposed answer uses Liu's Theorems 16.1 and 25.1 and Proposition 37.1. In that model a menu is a list of strategies prepared in advance. The trader chooses one for a specified law before trading. Applying the menu formula to the finite results gives a minimum of `n + 1` strategies for the four-strike examples.

Lean checks the finite mathematics. The financial reduction, invariance used to choose the grid, and menu formula are inputs from the preprint. This repository does not construct trading strategies or certify market execution. The examples are synthetic and require no exchange data.

## Optional numerical cross-check

In an environment with Python 3.12, use the [tested numerical dependencies](audit/requirements.txt). The output path must be new.

```sh
python3 -m pip install -r audit/requirements.txt
python3 -B audit/calendar_lp.py --drop 2 3 4 5 --out calendar-check.json
```

The [linear program](audit/calendar_lp.py) separately tests the bounded grid with zero excess. For a single added node above 27, the cutoff is `32 − 5/(20n+1)`. The five tests use a ceiling just below, at and just above that cutoff, then 32 and 47. Expected first empty rounds are `[0, n−1, n, n, n]`. The least common ceiling is 32 for this family.

The saved [reference output](examples/calendar.json) also records 104 single-call removals at ceiling 32. Each left a stable nonempty set. Solver iteration counts may vary. These floating-point checks do not establish global minimality of the number of dates or calls. The Lean proofs do not use a solver.

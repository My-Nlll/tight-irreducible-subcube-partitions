# Tight irreducible subcube partitions in Lean

The [paper](../paper/subcube-partitions.pdf) gives a self-contained proof. The project uses Lean `v4.33.0-rc1` and [Mathlib at a pinned commit](https://github.com/leanprover-community/mathlib4/tree/79d0395a1825a6264ad5d269e35e60537518955e). The files `lean-toolchain` and `lake-manifest.json` record the full dependency configuration.

## Build and check

From this directory, with Git and [elan](https://github.com/leanprover/elan) available, run

```sh
lake exe cache get
lake build
lake env leanchecker --fresh Subcube
```

The cache step downloads prebuilt Mathlib objects and can be omitted. Lake will build any missing dependencies. The last command replays the declarations, including imported declarations, in a fresh Lean environment.

The root module [Subcube.lean](Subcube.lean) imports the entire development. To inspect the statements and dependencies, save the following as a temporary file and run `lake env lean <filename>` from this directory.

```lean
import Subcube

#check Subcube.filmus_lower
#check Subcube.minimum_size
#check Subcube.minimal_weight_vectors
#print axioms Subcube.filmus_lower
#print axioms Subcube.minimum_size
#print axioms Subcube.minimal_weight_vectors
```

Each of these results uses only `propext`, `Classical.choice`, and `Quot.sound`. The finite checks for the three-dimensional examples use `decide +kernel`.

## What is proved

In [Basic.lean](Subcube/Basic.lean), a cell is a function from a coordinate type to `Option Bool`. The value `none` is a star. A partition covers every Boolean word exactly once. Tightness requires some cell to fix each coordinate. Irreducibility tests the union of every proper subfamily of size at least two against every face. [Faces.lean](Subcube/Faces.lean) proves the equivalent criterion used in the construction.

All names below are relative to the namespace `Subcube`.

| Result | Declaration | Module |
| --- | --- | --- |
| Lower bound on an arbitrary finite coordinate type | `lower_bound` | [Lower](Subcube/Lower.lean) |
| Lower bound on `Fin n` | `filmus_lower` | [Lower](Subcube/Lower.lean) |
| Exact minimum and attainment | `minimum_size`, `constructions` | [Minimum](Subcube/Minimum.lean) |
| Exact set of minimal weight vectors | `minimal_weight_vectors` | [Weights](Subcube/Weights.lean) |
| Minimum among direct alphabet expansions | `Expansion.expansion_minimum` | [Alphabet](Subcube/Alphabet.lean) |
| Bounds with repeated coordinates counted | `Decomposition.bounds`, `repetition_bound` | [Structure](Subcube/Structure.lean) |
| Irregular usage regions and exceptional probabilities | `irregular_regions`, `exceptional_bound` | [Structure](Subcube/Structure.lean), [Volumes](Subcube/Volumes.lean) |
| Equality in the nonsingular bound | `nonsingular_extremal_iff`, `AtomicFive.normal_form` | [Tree](Subcube/Tree.lean), [Shape](Subcube/Shape.lean) |
| Exact maximum variable count and sharpness | `nonsingular_maximum`, `sharp_examples` | [Sharpness](Subcube/Sharpness.lean) |

Weight profiles are extended by zero above the dimension. `Majorizes` compares every upper-tail sum, including the total. The two vectors are defined in [Profiles.lean](Subcube/Profiles.lean). The alphabet theorem concerns only lifts along coordinatewise surjections onto two symbols. All results about deficiency and nonsingularity are stated in the equivalent language of subcube partitions.

## Reading the lower bound

1. [Obstructions](Subcube/Obstructions.lean) and [Gluing](Subcube/Gluing.lean) connect minimal forbidden assignments with irreducibility.
2. [Sparse](Subcube/Sparse.lean), [Representatives](Subcube/Representatives.lean), and [Capacity](Subcube/Capacity.lean) give independent representatives for the allowed triples.
3. [Order](Subcube/Order.lean) and [Choice](Subcube/Choice.lean) put each non-root coordinate strictly between its two selected successors.
4. [Moments](Subcube/Moments.lean), [Witness](Subcube/Witness.lean), and [Generic](Subcube/Generic.lean) supply a common rational bias with the required nonzero determinants.
5. [Pairing](Subcube/Pairing.lean), [Dimension](Subcube/Dimension.lean), and [Lower](Subcube/Lower.lean) assemble the triangular pairing and count the independent columns.

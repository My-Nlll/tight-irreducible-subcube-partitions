import Subcube.Weights
import Subcube.Alphabet
import Subcube.Shape
import Subcube.Sharpness

/-! # Tight irreducible subcube partitions

* `Subcube.filmus_lower` is the lower bound for the Boolean cube.
* `Subcube.minimum_size` gives the exact minimum, including attainment.
* `Subcube.minimal_weight_vectors` characterizes all minimal weight vectors.
* `Subcube.Expansion.expansion_minimum` concerns direct alphabet expansions.
* `Subcube.Decomposition.bounds` controls repeated coordinates, irregular
  regions, and the contribution from cells with unique signs.
* `Subcube.nonsingular_maximum`, `Subcube.nonsingular_extremal_iff`,
  `Subcube.AtomicFive.normal_form`, and `Subcube.sharp_examples` give
  the sharp nonsingular bound, classification, and examples.
-/

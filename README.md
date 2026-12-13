# Tight irreducible subcube partitions

**Masiyuan Niu** · [Paper (PDF)](paper/subcube-partitions.pdf) · [Lean proofs](lean/README.md) · [Release](https://github.com/My-Nlll/tight-irreducible-subcube-partitions/releases/tag/v1.0.0)

For every $n \ge 3$, the minimum number of cells in a tight irreducible partition of the Boolean $n$-cube is **$2n-1$**.

The paper proves the sharp lower bound and characterizes the two minimal weight vectors. These are Conjectures 1 and 2 of [Filmus et al.](https://arxiv.org/abs/2212.14685v4) (14 and 28 in the [journal version](https://doi.org/10.37236/11862)).

| Result | Lean theorem |
| --- | --- |
| Lower bound | [`Subcube.filmus_lower`](lean/Subcube/Lower.lean#L72) |
| Exact minimum | [`Subcube.minimum_size`](lean/Subcube/Minimum.lean#L27) |
| Minimal weight vectors | [`Subcube.minimal_weight_vectors`](lean/Subcube/Weights.lean#L158) |

## Verify the proofs

With [elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
lake build
lake env leanchecker --fresh Subcube
```

The project pins Lean and Mathlib. The [theorem index](lean/README.md) also covers direct alphabet expansions and structural bounds.

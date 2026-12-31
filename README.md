**DOI:** [10.13140/rg.2.2.11907.13608](https://doi.org/10.13140/rg.2.2.11907.13608)

# Complete EFX for four agents and nine goods

This is the companion proof archive for *Three analytical proofs of complete EFX for four agents and nine goods*, by J. Bratby.

For every nonnegative additive real valuation profile on four agents and nine labelled indivisible goods, there is an allocation assigning each good exactly once. Each agent values its own bundle at least as highly as another agent's bundle after the removal of **any** of that bundle's goods. The statement includes ties and deletion of a physical good valued at zero by the observer.

| Agents | Goods | Main entry point |
|---:|---:|---|
| 4 | 9 | [Theorem and reading guide](THEOREM.md) |

## Proof routes

| Route | Hand proof | Lean |
|---|---|---|
| I. Funded receipts and priority exchanges | [Full argument](proof/funded-cut/complete.md) | [FundedCut.lean](lean/FundedCut.lean) |
| II. Bounded charity with analytical terminal cases | [Reduction](proof/bounded-charity/reduction.md) and [terminal proof](proof/bounded-charity/proof.md#7-the-complete-theorem) | [BoundedCharity.lean](lean/BoundedCharity.lean) |
| III. Favourite multiplicities and physical recuts | [Five-pattern argument and technical case notes](proof/favourite-patterns/complete-4x9.md) | [EFXFourThirdVerified.lean](lean/favourite-patterns/EFXFourThirdVerified.lean) |

Start with [THEOREM.md](THEOREM.md) for definitions, theorem names, proof dependencies, and instructions for checking the mathematics. See [VERIFY.md](VERIFY.md) for the pinned Lean build and the separate checks for all three routes. Each route has its own unconditional formal endpoint for the same existence theorem. A successful replay of any one route verifies that formal conclusion; replay all three to check all three formal arguments. Route III is organised as a case index and technical notes.

The existence theorem was previously established by Alkassar, Fouz and Mehlhorn ([arXiv:2608.08590](https://arxiv.org/abs/2608.08590)). The novelty claimed here is in the analytical arguments, not priority for existence.

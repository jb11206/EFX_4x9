# Verification evidence

The complete scripts for routes I and II passed in their recorded toolchains. The proof-producing commands were run with the following exact versions.

| Route | Lean | Mathlib commit |
|---|---|---|
| I. Funded receipts | 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| II. Bounded charity | 4.37.0-rc1, Lean commit `0b77e12952ad39077d80d8bd6b66d601f225c321` | `2dc7c52a612156bc7b283c0c429483a9529a5d29` |

The endpoint types have no assumed EFX-existence theorem or open case callbacks. Each reported the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The bounded-charity verification is not evidence of a successful 4.36.0 replay.

| Source in this archive | SHA-256 | Relation to checked input |
|---|---|---|
| lean/FundedCut.lean | 0f2593df03c4c6fae511f11bdf99fcbc19340769f442b992281071ba0a88d79c | Byte-identical to the checked source |
| lean/BoundedCharity.lean | d7fd4cefed35a848e5a15eeaf2a0109264aeb37548c44f141451d55d5ed2c1c0 | Only an introductory block comment differs from the checked input; no Lean commands or proof body changed |

The recorded public endpoints are:

~~~text
EFX4x9.efx_n4_m9                              [propext, Classical.choice, Quot.sound]
EFX4x9.efx_four_agents_nine_goods             [propext, Classical.choice, Quot.sound]
EFX4x9.complete_efx_four_agents_nine_goods   [propext, Classical.choice, Quot.sound]
EFX4x9.efx_exists_4x9                        [propext, Classical.choice, Quot.sound]
~~~

The separate [favourite-pattern endpoint audit](favourite-patterns-axioms.md) records the third proof's checks.

## Public source replays

The [GitHub Actions verification runs](https://github.com/jb11206/EFX_4x9/actions/workflows/verify.yml) record the exact checked commit, toolchain versions, current SHA-256 hashes (including `lean/BoundedCharity.lean`), and the endpoint audits. The table above describes the historical checks; it is not changed retrospectively. A successful completed run records a replay of the public source bytes at its commit.

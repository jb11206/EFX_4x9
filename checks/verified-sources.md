# Verification evidence

The original, complete Lean scripts for routes I and II passed Lean 4.36.0 at Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The endpoint types have no assumed EFX-existence theorem or open case callbacks. Each reported the standard axiom set [propext, Classical.choice, Quot.sound].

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

No successful end-to-end check of route III is implied by this table.

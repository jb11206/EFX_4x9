# Favourite-pattern endpoint audit

Only the reported logical axioms appear below. The two importing audit theorems independently check the fully expanded statement. The report records the actual Lean 4.36.0 run against the pinned Mathlib objects. It reuses kernel-checked intermediate objects. A clean source replay is documented in [VERIFY.md](../VERIFY.md).

```text
'EFXFourThird.efx_four_agents_nine_goods' depends on axioms: [Classical.choice, Quot.sound, propext]
'EFXFourThird.efx_four_agents_nine_goods_expanded' depends on axioms: [Classical.choice, Quot.sound, propext]
'EFXFourThirdReleaseAudit.checked_expanded_exact_type' depends on axioms: [Classical.choice, Quot.sound, propext]
'EFXFourThirdReleaseAudit.checked_main_exact_type' depends on axioms: [Classical.choice, Quot.sound, propext]
```

# The exact theorem and how to evaluate it

Let N be four agent labels and G nine good labels. A profile is a matrix v : N × G → ℝ≥0. Bundle values are sums. A complete allocation is a family (Xᵢ) of disjoint subsets partitioning G. The conclusion is vᵢ(Xᵢ) ≥ vᵢ(Xⱼ − {g}) for all i ≠ j and every g ∈ Xⱼ.

The target is EFX₀: zero observer-value goods are still tested, and inequalities are weak. Ordered labels do not impose a common valuation order. This is an existence theorem, not a claim about five agents or ten goods, algorithms of a particular runtime, or how many allocations exist.

## Reading with a human or an LLM

1. Read the exact statement and compare it with the final declarations below before reading auxiliary lemmas. Check that only nonnegativity remains as a quantified premise, and that assignment of every good and physical erasure are both present.
2. Read the selected hand proof in order. Follow references to the definitions of funded receipts, safe deletion targets, and the particular maximum used by that route. Source or champion reachability includes a length-zero path where specified.
3. At each reassignment, check that the packets are physically disjoint, cover the intended stock, and pay every actual deletion at the observer who must pay it. A condition that a bundle pays one favourite covers its competitors' **atom** heads only, unless another comparison covers wider heads.
4. Check perturbation and relabelling separately. Extending a good profile by continuity uses one constant physical allocation along a subsequence. Testing a deletion whose limiting value is zero is not optional.
5. Run the appropriate Lean source independently. A clean axiom report is not enough if a theorem still takes an unproved input. Check the printed declaration's type and the axioms together.

## Lean entry points

| File | Unconditional theorem | Expanded endpoint |
|---|---|---|
| [FundedCut](lean/FundedCut.lean) | EFX4x9.efx_n4_m9 | EFX4x9.efx_four_agents_nine_goods |
| [BoundedCharity](lean/BoundedCharity.lean) | EFX4x9.complete_efx_four_agents_nine_goods | EFX4x9.efx_exists_4x9 |
| [Favourite patterns](lean/favourite-patterns/EFXFourThirdVerified.lean) | EFXFourThird.efx_four_agents_nine_goods | EFXFourThird.efx_four_agents_nine_goods_expanded |

The funded-cut manuscript uses the three-agent, eight-good funded-cut argument contained in its appendix. The bounded-charity hand proof credits the bounded-charity update framework and includes a three-agent appendix following Chaudhury, Garg and Mehlhorn. Its exact Lean implementation instead proves the limited three-agent, eight-good funded-cut result in the same file and uses it at the dominant-good step. The bounded-charity hand theorem also treats fewer than nine goods by zero padding; the Lean artifact linked above proves the stated exactly-nine-goods theorem. These distinctions do not change the main 4×9 conclusion.

The favourite-pattern route classifies the first physical favourite (choose one fixed label order for ties). Its five cases are 1+1+1+1, 2+1+1, 2+2, 3+1, and 4. The common-favourite proof supplies the exact input to the 3+1 case, not the reverse. The separate internal scalar allocations in the two-clan proof do not change these five outer cases. The formal endpoint fills every intermediate completion hypothesis using the same route's proved cases, not another complete 4×9 theorem or a solver certificate.

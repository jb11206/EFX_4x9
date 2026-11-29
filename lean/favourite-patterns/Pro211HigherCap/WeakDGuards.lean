import EFXFourThird.ThreeAnchorRouter

/-!
# Exact higher-cap ordinary and weak-D budgets

Pinned route: `three-anchors-higher-capped-ordinary-weak-d-complete.md`
and its common-maxima / no-funded correction, at hand-proof commit
`21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24`.

The no-funded result needs only D's actual native top pair and the strict
failure of individual funding outside that pair. It does not assume that
C's outside quartet is poor, nor that D's surplus pays two outside atoms.
All head statements quantify over every physical deletion, including a
zero-priced deleted good. UNCHECKED SOURCE: no Lean runtime was available.
-/

namespace Pro211HigherCap

open EFXFourThird EFXThirdMethod.Foundation

/-- A two-good head in `f + S` is a pure pair or the actual mixed pair
`f + t`. This uses physical cardinality, not the number of positive prices. -/
theorem higher_ordinary_two_atom_guard
    {v : Valuation} {i : Agent} {L S : Finset Good}
    {f : Good} {budget : ℝ}
    (sub : S ⊆ L)
    (pure : ∀ T : Finset Good, T ⊆ L → T.card = 2 → value v i T ≤ budget)
    (mixed : ∀ t ∈ S, v i f + v i t ≤ budget)
    (T : Finset Good) (hT : T ⊆ insert f S) (two : T.card = 2) :
    value v i T ≤ budget := by
  classical
  by_cases hf : f ∈ T
  · have one : (T.erase f).card = 1 := by
      rw [Finset.card_erase_of_mem hf,two]
    obtain ⟨t,ht⟩ := Finset.card_eq_one.mp one
    have htm : t ∈ T.erase f := by rw [ht]; simp
    have htn : t ≠ f := (Finset.mem_erase.mp htm).1
    have htS : t ∈ S :=
      (Finset.mem_insert.mp (hT (Finset.mem_of_mem_erase htm))).resolve_left htn
    have old := value_erase v i f T hf
    rw [ht] at old
    have single : value v i ({t} : Finset Good) = v i t := by simp [value]
    rw [single] at old
    linarith [mixed t htS]
  · apply pure T _ two
    intro t ht
    exact sub ((Finset.mem_insert.mp (hT ht)).resolve_left
      (fun he => hf (he ▸ ht)))

/-- The weak one-atom C condition is `gamma >= a_C`, including equality. -/
theorem weak_C_one_atom_mixed_guard
    {v : Valuation} {S : Finset Good} {y z a : Good}
    (maximum : ∀ s ∈ S, v 2 s ≤ v 2 a)
    (gap : v 2 a ≤ v 2 y - v 2 z) :
    ∀ s ∈ S, v 2 z + v 2 s ≤ v 2 y := by
  intro s hs
  linarith [maximum s hs]

/-- C's pure cap and one-atom gap pay every ordinary two-good head. -/
theorem weak_C_one_atom_ordinary_pair
    {v : Valuation} {L P : Finset Good} {y z a : Good}
    (capC : NativePurePairCap v 2 y L)
    (maximum : ∀ s ∈ L \ P, v 2 s ≤ v 2 a)
    (gap : v 2 a ≤ v 2 y - v 2 z)
    (T : Finset Good) (hT : T ⊆ insert z (L \ P)) (two : T.card = 2) :
    value v 2 T ≤ v 2 y := by
  exact higher_ordinary_two_atom_guard
    (fun t ht => (Finset.mem_sdiff.mp ht).1)
    (fun Q hQ hTwo => capC Q hQ hTwo)
    (weak_C_one_atom_mixed_guard maximum gap) T hT two

/-- Every physical deletion from an ordinary C triple is paid. -/
theorem weak_C_one_atom_triple_heads
    {v : Valuation} {L P : Finset Good} {y z a : Good}
    (capC : NativePurePairCap v 2 y L)
    (maximum : ∀ s ∈ L \ P, v 2 s ≤ v 2 a)
    (gap : v 2 a ≤ v 2 y - v 2 z)
    (Q : Finset Good) (hQ : Q ⊆ insert z (L \ P)) (three : Q.card = 3) :
    ∀ g ∈ Q, value v 2 (Q.erase g) ≤ v 2 y := by
  intro g hg
  have two : (Q.erase g).card = 2 := by
    rw [Finset.card_erase_of_mem hg,three]
  exact weak_C_one_atom_ordinary_pair capC maximum gap (Q.erase g)
    ((Finset.erase_subset _ _).trans hQ) two

/-- The native D pair pays an ordinary mixed head under the one-pad
margin `delta >= max_D S`; equality is admitted. -/
theorem one_pad_D_mixed_guard
    {v : Valuation} {L : Finset Good} {z p q : Good}
    (margin : ∀ t ∈ L \ ({p,q} : Finset Good),
      v 3 t ≤ value v 3 ({p,q} : Finset Good) - v 3 z) :
    ∀ t ∈ L \ ({p,q} : Finset Good),
      v 3 z + v 3 t ≤ value v 3 ({p,q} : Finset Good) := by
  intro t ht
  linarith [margin t ht]

/-- D's top-pair comparison plus its actual one-pad mixed margin. -/
theorem one_pad_D_ordinary_pair
    {v : Valuation} {L : Finset Good} {z p q : Good}
    (top : TopTwo v 3 L p q)
    (margin : ∀ t ∈ L \ ({p,q} : Finset Good),
      v 3 t ≤ value v 3 ({p,q} : Finset Good) - v 3 z)
    (T : Finset Good)
    (hT : T ⊆ insert z (L \ ({p,q} : Finset Good))) (two : T.card = 2) :
    value v 3 T ≤ value v 3 ({p,q} : Finset Good) := by
  exact higher_ordinary_two_atom_guard
    (fun t ht => (Finset.mem_sdiff.mp ht).1)
    (fun Q hQ hTwo => top.value_maximal hQ hTwo)
    (one_pad_D_mixed_guard margin) T hT two

/-- Every physical deletion from an ordinary D triple is paid by raw P. -/
theorem one_pad_D_triple_heads
    {v : Valuation} {L : Finset Good} {z p q : Good}
    (top : TopTwo v 3 L p q)
    (margin : ∀ t ∈ L \ ({p,q} : Finset Good),
      v 3 t ≤ value v 3 ({p,q} : Finset Good) - v 3 z)
    (Q : Finset Good)
    (hQ : Q ⊆ insert z (L \ ({p,q} : Finset Good))) (three : Q.card = 3) :
    ∀ g ∈ Q, value v 3 (Q.erase g) ≤ value v 3 ({p,q} : Finset Good) := by
  intro g hg
  have two : (Q.erase g).card = 2 := by
    rw [Finset.card_erase_of_mem hg,three]
  exact one_pad_D_ordinary_pair top margin (Q.erase g)
    ((Finset.erase_subset _ _).trans hQ) two

/-- If every outside mark other than a is individually unfunded, D's
physical receipt z+a strictly pays every pure triple after a is removed.

The proof removes one physical outside mark from a triple. Its remaining
physical pair costs at most native P by `TopTwo.value_maximal`. No C-wide
poverty assumption, positive-price deletion convention, or two-pad D
surplus hypothesis is present. -/
theorem weak_D_no_funded_pure_three
    {v : Valuation} {L : Finset Good} {z p q a : Good}
    (top : TopTwo v 3 L p q)
    (unfunded : ∀ d ∈ L \ ({p,q} : Finset Good), d ≠ a →
      value v 3 ({p,q} : Finset Good) - v 3 z + v 3 d < v 3 a)
    (T : Finset Good) (hT : T ⊆ L.erase a) (three : T.card = 3) :
    value v 3 T < v 3 z + v 3 a := by
  classical
  let P : Finset Good := {p,q}
  have pSize : P.card = 2 := top.pair_size
  have outside : ∃ d ∈ T, d ∉ P := by
    by_contra! inside
    have sizes := Finset.card_le_card inside
    rw [three,pSize] at sizes
    omega
  obtain ⟨d,hdT,hdP⟩ := outside
  have hdL : d ∈ L := Finset.mem_of_mem_erase (hT hdT)
  have hda : d ≠ a := (Finset.mem_erase.mp (hT hdT)).1
  have hdS : d ∈ L \ P := Finset.mem_sdiff.mpr ⟨hdL,hdP⟩
  have two : (T.erase d).card = 2 := by
    rw [Finset.card_erase_of_mem hdT,three]
  have sub : T.erase d ⊆ L := by
    intro g hg
    exact Finset.mem_of_mem_erase (hT (Finset.mem_of_mem_erase hg))
  have pair : value v 3 (T.erase d) ≤ value v 3 P := top.value_maximal sub two
  have pay := unfunded d hdS hda
  change value v 3 P - v 3 z + v 3 d < v 3 a at pay
  have whole := value_erase v 3 d T hdT
  linarith

/-- Literal weak-D quartet heads. A deleted good may have value zero. -/
theorem weak_D_no_funded_quartet_heads
    {v : Valuation} {L : Finset Good} {z p q a : Good}
    (top : TopTwo v 3 L p q)
    (unfunded : ∀ d ∈ L \ ({p,q} : Finset Good), d ≠ a →
      value v 3 ({p,q} : Finset Good) - v 3 z + v 3 d < v 3 a)
    (Q : Finset Good) (hQ : Q ⊆ L.erase a) (four : Q.card = 4) :
    ∀ g ∈ Q, value v 3 (Q.erase g) ≤ v 3 z + v 3 a := by
  intro g hg
  have three : (Q.erase g).card = 3 := by
    rw [Finset.card_erase_of_mem hg,four]
  exact (weak_D_no_funded_pure_three top unfunded (Q.erase g)
    ((Finset.erase_subset _ _).trans hQ) three).le

end Pro211HigherCap

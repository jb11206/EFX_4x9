import Pro4AllShared.EightIndirectCBase

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

def old : Agent → Finset Good := ![{1,2,3},{4,5},{0},{6,7}]

/-- Graph and own-mark consequences at the literal indirect sole-unsafe-C
entrance. All choice ranks concern the same physical labels. -/
structure StartPrices (v : Valuation) : Prop where
  triple_guard : ∀ i, value v i ({1,2,3} : Finset Good) ≤ value v i (old i)
  pair_guard : ∀ i, value v i ({4,5} : Finset Good) ≤ value v i (old i)
  a_funded : v 0 0 ≤ v 0 1 + v 0 2 + v 0 3
  a_Q : v 0 6 + v 0 7 ≤ v 0 1 + v 0 2 + v 0 3
  b_funded : v 1 0 ≤ v 1 4 + v 1 5
  b_to_d : v 1 4 + v 1 5 < v 1 6 + v 1 7
  d_deficient : v 3 6 + v 3 7 < v 3 0
  a_cash : v 0 1 + v 0 2 + v 0 3 < v 0 4 + v 0 8
  c_cash : v 2 0 < v 2 1 + v 2 8
  c_Q : v 2 6 + v 2 7 ≤ v 2 0
  pair_cones : ∀ i, i = 2 ∨ i = 3 → ∀ g ∈ ({4,5} : Finset Good),
    v i g + v i 8 ≤ value v i (old i)
  triple_safe : ∀ i, i ≠ 2 → ∀ g ∈ ({1,2,3} : Finset Good),
    v i g + v i 8 ≤ value v i (old i)
  b_refunds : v 1 8 ≤ v 1 4 ∧ v 1 8 ≤ v 1 5
  d_refunds : v 3 8 ≤ v 3 6 ∧ v 3 8 ≤ v 3 7
  m_greatest_C : v 2 2 ≤ v 2 1 ∧ v 2 3 ≤ v 2 1
  r_greatest_B : v 1 3 ≤ v 1 2
  a_greatest_B : v 1 7 ≤ v 1 6

end Pro4AllShared.IndirectC

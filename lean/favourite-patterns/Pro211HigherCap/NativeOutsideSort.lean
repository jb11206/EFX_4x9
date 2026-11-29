import Pro211HigherCap.NativeNumeric

/-! Sort the four remaining physical labels without altering the native
pair or any anchor. Equal singleton values are selected by FirstMax.
                                                   -/
namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem exists_native_outside_sort (v : Valuation) (i : Agent) :
    ∃ e : Equiv.Perm Good,
      (∀ t : Good, t.val < 5 → e t = t) ∧
      v i (e 8) ≤ v i (e 7) ∧
      v i (e 7) ≤ v i (e 6) ∧
      v i (e 6) ≤ v i (e 5) := by
  classical
  let S : Finset Good := {5,6,7,8}
  have sc : S.card = 4 := by decide
  obtain ⟨g,hg⟩ := exists_firstMax v i S (by decide)
  have kc : (S.erase g).card = 3 := by
    rw [Finset.card_erase_of_mem hg.mem,sc]
  obtain ⟨k,hk⟩ := exists_firstMax v i (S.erase g)
    (Finset.card_pos.mp (by rw [kc]; decide))
  have rc : ((S.erase g).erase k).card = 2 := by
    rw [Finset.card_erase_of_mem hk.mem,kc]
  obtain ⟨r,hr⟩ := exists_firstMax v i ((S.erase g).erase k)
    (Finset.card_pos.mp (by rw [rc]; decide))
  have one : (((S.erase g).erase k).erase r).card = 1 := by
    rw [Finset.card_erase_of_mem hr.mem,rc]
  obtain ⟨s,hsEq⟩ := Finset.card_eq_one.mp one
  have hs : s ∈ ((S.erase g).erase k).erase r := by rw [hsEq]; simp
  have gS : g ∈ S := hg.mem
  have kS : k ∈ S := Finset.mem_of_mem_erase hk.mem
  have rS : r ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr.mem)
  have sS : s ∈ S := Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
  have gk : g ≠ k := (Finset.mem_erase.mp hk.mem).1.symm
  have gr : g ≠ r := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr.mem)).1.symm
  have gs : g ≠ s := (Finset.mem_erase.mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))).1.symm
  have kr : k ≠ r := (Finset.mem_erase.mp hr.mem).1.symm
  have ks : k ≠ s := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hs)).1.symm
  have rs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
  have notAnchor : ∀ a ∈ S, ∀ b : Good, b.val < 5 → a ≠ b := by
    decide
  have g0 : g ≠ 0 := notAnchor g gS 0 (by decide)
  have g1 : g ≠ 1 := notAnchor g gS 1 (by decide)
  have g2 : g ≠ 2 := notAnchor g gS 2 (by decide)
  have g3 : g ≠ 3 := notAnchor g gS 3 (by decide)
  have g4 : g ≠ 4 := notAnchor g gS 4 (by decide)
  have k0 : k ≠ 0 := notAnchor k kS 0 (by decide)
  have k1 : k ≠ 1 := notAnchor k kS 1 (by decide)
  have k2 : k ≠ 2 := notAnchor k kS 2 (by decide)
  have k3 : k ≠ 3 := notAnchor k kS 3 (by decide)
  have k4 : k ≠ 4 := notAnchor k kS 4 (by decide)
  have r0 : r ≠ 0 := notAnchor r rS 0 (by decide)
  have r1 : r ≠ 1 := notAnchor r rS 1 (by decide)
  have r2 : r ≠ 2 := notAnchor r rS 2 (by decide)
  have r3 : r ≠ 3 := notAnchor r rS 3 (by decide)
  have r4 : r ≠ 4 := notAnchor r rS 4 (by decide)
  have s0 : s ≠ 0 := notAnchor s sS 0 (by decide)
  have s1 : s ≠ 1 := notAnchor s sS 1 (by decide)
  have s2 : s ≠ 2 := notAnchor s sS 2 (by decide)
  have s3 : s ≠ 3 := notAnchor s sS 3 (by decide)
  have s4 : s ≠ 4 := notAnchor s sS 4 (by decide)
  let f : Good → Good := ![0,1,2,3,4,g,k,r,s]
  have inj : Function.Injective f := by
    intro a b eq
    fin_cases a <;> fin_cases b <;>
      simp_all [f,g0.symm,g1.symm,g2.symm,g3.symm,g4.symm,k0.symm,k1.symm,k2.symm,k3.symm,k4.symm,r0.symm,r1.symm,r2.symm,r3.symm,r4.symm,s0.symm,s1.symm,s2.symm,s3.symm,s4.symm,
        gk.symm,gr.symm,gs.symm,kr.symm,ks.symm,rs.symm]
  let e : Equiv.Perm Good := Equiv.ofBijective f
    ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨e,?_,?_,?_,?_⟩
  · intro t ht
    fin_cases t <;> norm_num at ht <;> rfl
  · exact hr.greatest s (Finset.mem_of_mem_erase hs)
  · exact hk.greatest r (Finset.mem_of_mem_erase hr.mem)
  · exact hg.greatest k kS

end Pro211HigherCap

import EFXFourThird.PaddedNativeYComplete

/-! Literal complementary balanced cuts from the P-wide native corridor. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- Partition the same six active labels into pure P+u and y+s+t.
The physical statement is symmetric in the three outside labels. -/
theorem padded_native_balanced_stock
    {v : Valuation} {x y z r u s t : Good} {P : Finset Good}
    (h : PaddedNative v (threeTails x y z) y z r P)
    (hu : u ≠ s) (hut : u ≠ t) (hst : s ≠ t)
    (spread : ({u,s,t} : Finset Good) = (threeTails x y z).erase r \ P) :
    let X := insert u P
    let Y := insert t (insert s ({y} : Finset Good))
    ScalarStock (insert y ((threeTails x y z).erase r)) X Y ∧ X.card = 3 ∧ Y.card = 3 ∧
      y ∉ X ∧ Disjoint Y P := by
  dsimp
  let N := (threeTails x y z).erase r
  have hp (q : Good) (hq : q ∈ ({u,s,t} : Finset Good)) : q ∈ N ∧ q ∉ P := by
    rw [spread] at hq
    exact Finset.mem_sdiff.mp hq
  obtain ⟨huN,huP⟩ := hp u (by simp)
  obtain ⟨hsN,hsP⟩ := hp s (by simp)
  obtain ⟨htN,htP⟩ := hp t (by simp)
  have hyN : y ∉ N := fun hy => (threeTails_avoids (Finset.mem_of_mem_erase hy)).2.1 rfl
  have hyP : y ∉ P := fun h0 => hyN (h.pair_sub h0)
  have huy := (threeTails_avoids (Finset.mem_of_mem_erase huN)).2.1
  have hsy := (threeTails_avoids (Finset.mem_of_mem_erase hsN)).2.1
  have hty := (threeTails_avoids (Finset.mem_of_mem_erase htN)).2.1
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg with he | he
    · rw [he] at hg'
      simpa [hut,hu,huy] using hg'
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hg'
      rcases hg' with hh | hh | hh
      · exact htP (hh ▸ he)
      · exact hsP (hh ▸ he)
      · exact hyP (hh ▸ he)
  · ext q
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    have hpq : q ∈ N ∧ q ∉ P ↔ q = u ∨ q = s ∨ q = t := by
      rw [← Finset.mem_sdiff,← spread]
      simp
    have incl : q ∈ P → q ∈ N := fun hq => h.pair_sub hq
    tauto
  · simp [Finset.card_insert_of_notMem,huP,h.pair_size]
  · simp [Finset.card_insert_of_notMem,hst.symm,hsy,hty]
  · simp [huy.symm,hyP]
  · simp [Finset.disjoint_insert_left,htP,hsP,hyP]

/-- First comparison in the exact P-wide proof. C pays the y+b+c
two-heads directly, and only B's actual pure-wide tariff is tested. -/
theorem padded_native_p_wide_first_balanced
    {v : Valuation} {x y z r a b c : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (h : PaddedNative v (threeTails x y z) y z r P)
    (ord : PaddedOrderedTails v ((threeTails x y z).erase r) P a b c)
    (B C : Finset Good) (hB : B = insert c (insert b ({y} : Finset Good)))
    (hC : C = insert a P)
    (bC : ∀ g ∈ C, value v 1 (C.erase g) ≤ value v 1 B) : HasCompleteEFX v := by
  subst B; subst C
  let B := insert c (insert b ({y} : Finset Good))
  let C := insert a P
  let E := ({b,c} : Finset Good)
  obtain ⟨hStock,hCc,hBc,hyC,bP⟩ := padded_native_balanced_stock h ord.ab ord.ac ord.bc ord.physical
  have bf := atom_le_whole_of_member ctx.nonnegative 1 B (by simp [B] : y ∈ B)
  have aOutside : a ∉ P := by
    have ha : a ∈ ({a,b,c} : Finset Good) := by simp
    rw [ord.physical] at ha
    exact (Finset.mem_sdiff.mp ha).2
  have cf : v 2 y + v 2 a ≤ value v 2 C := by
    rw [value_insert v 2 a P aOutside]
    linarith [h.c_paid]
  have vy : Favorite v 2 y := ctx.favorites 2
  have cE : E.card = 2 := by simp [E,Finset.card_insert_of_notMem,ord.bc]
  have yE : y ∉ E := by
    have hb : b ∈ ({a,b,c} : Finset Good) := by simp
    have hc : c ∈ ({a,b,c} : Finset Good) := by simp
    rw [ord.physical] at hb hc
    have hyb := (threeTails_avoids (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb).1)).2.1
    have hyc := (threeTails_avoids (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hc).1)).2.1
    simp [E,hyb.symm,hyc.symm]
  have bEq : B = insert y E := by ext g; simp [B,E]; tauto
  have payE : value v 2 E ≤ value v 2 C := by
    rw [value_physical_pair v 2 ord.bc]
    linarith [vy b,ord.price_ab,ord.price_bc]
  have cB : ∀ g ∈ B, value v 2 (B.erase g) ≤ value v 2 C := by
    rw [bEq]
    refine literal_insert_pair_heads 2 E y _ cE yE payE ?_
    intro s hs
    rcases Finset.mem_insert.mp hs with he | he
    · rw [he]; linarith [ord.price_ab]
    · rw [Finset.mem_singleton.mp he]; linarith [ord.price_ab,ord.price_bc]
  exact padded_native_fixed_middle_3x3 ctx h.pad_mem B C hStock.symm hBc hCc
    (padded_native_active_two_heads ctx P h B hStock.right_subset (fun _ => bP))
    (padded_native_active_two_heads ctx P h C hStock.left_subset (fun he => False.elim (hyC he)))
    bf (by linarith [ctx.nonnegative 2 a]) bC cB

/-- If B rejects the first balanced trial, the unpaid physical head is
either the entire P pair or a+one retained P atom. No favorite rank or
price comparison is substituted for the actual deletion. -/
theorem padded_native_p_wide_first_B_tariff
    {v : Valuation} {a : Good} {P B : Finset Good} (hP : P.card = 2) (ha : a ∉ P)
    (veto : ¬ ∀ g ∈ insert a P, value v 1 ((insert a P).erase g) ≤ value v 1 B) :
    value v 1 B < value v 1 P ∨
      ∃ p ∈ P, value v 1 B < v 1 a + v 1 p := by
  push Not at veto
  obtain ⟨g,hg,hv⟩ := veto
  by_cases he : g = a
  · subst g
    rw [Finset.erase_insert ha] at hv
    exact Or.inl hv
  have hgP := (Finset.mem_insert.mp hg).resolve_left he
  have size : (P.erase g).card = 1 := by rw [Finset.card_erase_of_mem hgP,hP]
  obtain ⟨p,heq⟩ := Finset.card_eq_one.mp size
  have hp : p ∈ P :=
    Finset.mem_of_mem_erase (show p ∈ P.erase g by simp [heq])
  have hap : a ≠ p := fun hn => ha (hn.symm ▸ hp)
  rw [Finset.erase_insert_of_ne (Ne.symm he),heq,value_physical_pair v 1 hap] at hv
  exact Or.inr ⟨p,hp,hv⟩

end EFXFourThird

import EFXFourThird.LowerCapLowFiveRouter

/-! The next exact strong-B low-five entrance: legal physical D pads,
their ranks, and the no-Hall mandatory C supports. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure LowerCapLegalPad (v : Valuation) (x y z p : Good) : Prop where
  native : p ∈ threeTails x y z
  pays : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase p →
    H.card = 3 → value v 3 H ≤ v 3 z + v 3 p
  cheap : ∃ t ∈ (threeTails x y z).erase p, v 3 t ≤ v 3 p

theorem lower_cap_legal_pad_under_two_exceptions
    {v : Valuation} {x y z p : Good} (ctx : OrientedThreeAnchors v x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pL : p ∈ threeTails x y z) (E : Finset Good) (ec : E.card ≤ 2)
    (bound : ∀ a ∈ (threeTails x y z).erase p, a ∉ E → v 3 a ≤ v 3 p) :
    LowerCapLegalPad v x y z p := by
  let F := (threeTails x y z).erase p
  have pick (H : Finset Good) (hF : H ⊆ F) (hc : H.card = 3) :
      ∃ a ∈ H, v 3 a ≤ v 3 p := by
    have nd : ¬ H ⊆ E := by
      intro he
      have en := Finset.card_le_card he
      omega
    obtain ⟨a,ha,ae⟩ := Finset.not_subset.mp nd
    exact ⟨a,ha,bound a (hF ha) ae⟩
  refine ⟨pL,?_,?_⟩
  · intro H hh hc
    obtain ⟨a,ha,av⟩ := pick H hh hc
    have cs : (H.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,hc]
    have pay := dCap (H.erase a) ((Finset.erase_subset _ _).trans
      (hh.trans (Finset.erase_subset _ _))) cs
    linarith [value_erase v 3 a H ha]
  have fc : F.card = 5 := by
    change ((threeTails x y z).erase p).card = 5
    rw [Finset.card_erase_of_mem pL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  obtain ⟨H,hf,hc⟩ := Finset.exists_subset_card_eq (s := F) (n := 3) (by omega)
  obtain ⟨a,ha,pay⟩ := pick H hf hc
  exact ⟨a,hf ha,pay⟩

theorem lower_cap_legal_second_and_third
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (qL : q ∈ threeTails x y z) :
    ∃ m n : Good,
      m ∈ (threeTails x y z).erase q ∧ n ∈ ((threeTails x y z).erase q).erase m ∧
      (∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m) ∧
      (∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n) ∧
      LowerCapLegalPad v x y z m ∧ LowerCapLegalPad v x y z n := by
  let L := threeTails x y z
  let F := L.erase q
  have fc : F.card = 5 := by
    change ((threeTails x y z).erase q).card = 5
    rw [Finset.card_erase_of_mem qL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  obtain ⟨m,hm,mMax⟩ := Finset.exists_max_image F (v 3) (Finset.card_pos.mp (by omega))
  let E := F.erase m
  have eC : E.card = 4 := by change (F.erase m).card = 4; rw [Finset.card_erase_of_mem hm,fc]
  obtain ⟨n,hn,nMax⟩ := Finset.exists_max_image E (v 3) (Finset.card_pos.mp (by omega))
  have mL := Finset.mem_of_mem_erase hm
  have nL := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)
  have qm := (Finset.mem_erase.mp hm).1.symm
  refine ⟨m,n,hm,hn,mMax,nMax,?_,?_⟩
  · refine lower_cap_legal_pad_under_two_exceptions ctx dCap mL {q} (by simp) ?_
    intro a ha hNo
    have an : a ≠ q := fun he => hNo (Finset.mem_singleton.mpr he)
    exact mMax a (Finset.mem_erase.mpr ⟨an,Finset.mem_of_mem_erase ha⟩)
  · refine lower_cap_legal_pad_under_two_exceptions ctx dCap nL {q,m}
      (by simp [Finset.card_insert_of_notMem,qm]) ?_
    intro a ha hNo
    have an : a ≠ q := fun he => hNo (Finset.mem_insert.mpr (Or.inl he))
    have am : a ≠ m := fun he => hNo (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he)))
    exact nMax a (Finset.mem_erase.mpr ⟨am,Finset.mem_erase.mpr ⟨an,Finset.mem_of_mem_erase ha⟩⟩)

theorem lower_cap_legal_pad_mandatory_at_C
    {v : Valuation} {x y z p : Good} (ctx : OrientedThreeAnchors v x y z)
    (pad : LowerCapLegalPad v x y z p)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z → H.card = 3 → value v 1 H ≤ v 1 y)
    (noHall : ∀ a b : Good, ¬ ShiftedHallPaid v x y z a b)
    (G : Finset Good) (gL : G ⊆ threeTails x y z) (gc : G.card ≤ 4)
    (paid : v 2 y ≤ value v 2 G) : p ∈ G := by
  by_contra pNot
  let F := (threeTails x y z).erase p
  have gf : G ⊆ F := by
    intro g hg
    exact Finset.mem_erase.mpr ⟨fun he => pNot (he ▸ hg),gL hg⟩
  have fc : F.card = 5 := by
    change ((threeTails x y z).erase p).card = 5
    rw [Finset.card_erase_of_mem pad.native,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  obtain ⟨T,gT,tf,tc⟩ := Finset.exists_subsuperset_card_eq gf gc (by omega : 4 ≤ F.card)
  obtain ⟨a,ha,eq⟩ := shifted_hall_pure_quartet_omission ctx pad.native T tf tc
  apply noHall a p
  refine ⟨pad.native,ha,?_,?_,?_⟩
  · rw [eq]
    exact paid.trans (value_subset_monotone ctx.nonnegative 2 gT)
  · intro g hg
    rw [eq] at hg ⊢
    have q := b3 (T.erase g) ((Finset.erase_subset _ _).trans (tf.trans (Finset.erase_subset _ _)))
      (by rw [Finset.card_erase_of_mem hg,tc])
    exact q.trans (le_add_of_nonneg_right (ctx.nonnegative 1 a))
  · intro g hg
    rw [eq] at hg ⊢
    exact pad.pays _ ((Finset.erase_subset _ _).trans tf)
      (by rw [Finset.card_erase_of_mem hg,tc])

end EFXFourThird

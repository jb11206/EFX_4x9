import EFXFourThird.MandatoryAnchoredStock

/-! The explicit three-way B scalar cut y/z/R in the strong-B
mandatory endgame, retaining all physical labels and one/two pads. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure RankedThree (v : Valuation) (i : Agent) (R : Finset Good) (a b c : Good) : Prop where
  covers : R = {a,b,c}
  nab : a ≠ b
  nac : a ≠ c
  nbc : b ≠ c
  ab : v i b ≤ v i a
  bc : v i c ≤ v i b

theorem exists_ranked_three
    (v : Valuation) (i : Agent) (R : Finset Good) (rc : R.card = 3) :
    ∃ a b c, RankedThree v i R a b c := by
  obtain ⟨a,ha,amax⟩ := Finset.exists_max_image R (v i) (Finset.card_pos.mp (by rw [rc]; decide))
  let S := R.erase a
  have sc : S.card = 2 := by change (R.erase a).card = 2; rw [Finset.card_erase_of_mem ha,rc]
  obtain ⟨b,hb,bmax⟩ := Finset.exists_max_image S (v i) (Finset.card_pos.mp (by rw [sc]; decide))
  have tc : (S.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb,sc]
  obtain ⟨c,he⟩ := Finset.card_eq_one.mp tc
  have hc : c ∈ S.erase b := by simp [he]
  have cs := Finset.mem_of_mem_erase hc
  have full := Finset.insert_erase ha
  have left := Finset.insert_erase hb
  rw [he] at left
  change insert a S = R at full
  rw [← left] at full
  exact ⟨a,b,c,full.symm,(Finset.mem_erase.mp hb).1.symm,
    (Finset.mem_erase.mp cs).1.symm,(Finset.mem_erase.mp hc).1.symm,
    amax b (Finset.mem_of_mem_erase hb),bmax c cs⟩

theorem RankedThree.firstMem {v : Valuation} {i : Agent} {R : Finset Good} {a b c : Good}
    (rank : RankedThree v i R a b c) : a ∈ R := by simp [rank.covers]

theorem RankedThree.secondMem {v : Valuation} {i : Agent} {R : Finset Good} {a b c : Good}
    (rank : RankedThree v i R a b c) : b ∈ R := by simp [rank.covers]

theorem RankedThree.thirdMem {v : Valuation} {i : Agent} {R : Finset Good} {a b c : Good}
    (rank : RankedThree v i R a b c) : c ∈ R := by simp [rank.covers]

theorem RankedThree.top_pair
    {v : Valuation} {i : Agent} {R : Finset Good} {a b c : Good}
    (rank : RankedThree v i R a b c) (T : Finset Good) (ts : T ⊆ R) (tc : T.card = 2) :
      value v i T ≤ v i a + v i b := by
  let P := ({a,b} : Finset Good)
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,rank.nab]
  rw [← value_physical_pair v i rank.nab]
  apply pure_equal_card_exchange_bound i P T (pc.trans tc.symm) (v i b)
  · intro d hd
    rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hd).1 with e | e
    · rw [e]; exact rank.ab
    · rw [Finset.mem_singleton.mp e]
  · intro d hd
    obtain ⟨dt,dn⟩ := Finset.mem_sdiff.mp hd
    have h := ts dt
    rw [rank.covers] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with e | e | e
    · subst d; exact (dn (Finset.mem_insert_self _ _)).elim
    · subst d; exact (dn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
    · rw [e]; exact rank.bc

set_option maxHeartbeats 2700000 in
theorem mandatory_B_anchored_scalar_cut
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (rBelow : ∀ T : Finset Good, T ⊆ R → value v 1 T ≤ v 1 z)
    (fee : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧ v 1 y ≤ v 1 z + value v 1 T) :
    ∃ S T : Finset Good, ScalarStock R S T ∧ S.card ≤ 2 ∧ T.card ≤ 2 ∧
      ScalarIsEFX v 1 (insert y S) (insert z T) := by
  obtain ⟨a,b,c,r⟩ := exists_ranked_three v 1 R gs.rCard
  have aR := r.firstMem
  have bR := r.secondMem
  have cR := r.thirdMem
  have ra := (threeTails_avoids (gs.rSub aR)).2
  have rb := (threeTails_avoids (gs.rSub bR)).2
  have rc := (threeTails_avoids (gs.rSub cR)).2
  have av : v 1 a ≤ v 1 z := by simpa [value] using rBelow {a} (Finset.singleton_subset_iff.mpr aR)
  have bv : v 1 b ≤ v 1 z := r.ab.trans av
  have cv : v 1 c ≤ v 1 z := r.bc.trans bv
  have ceil : ∀ d ∈ R, v 1 d ≤ v 1 z := by
    intro d hd
    simpa [value] using rBelow {d} (Finset.singleton_subset_iff.mpr hd)
  have cost (f d e : Good) (nde : d ≠ e) (fd : f ≠ d) (fe : f ≠ e) :
      value v 1 (insert f ({d,e} : Finset Good)) = v 1 f + (v 1 d + v 1 e) := by
    rw [value_insert v 1 f _ (by simp [fd,fe]),value_physical_pair v 1 nde]
  have pairHeads (f d : Good) (r0 : ℝ) (hf : v 1 f ≤ r0) (hd : v 1 d ≤ r0) :
      ∀ g ∈ insert f ({d} : Finset Good),
        value v 1 ((insert f ({d} : Finset Good)).erase g) ≤ r0 := by
    apply literal_small_packet_head_from_atom_caps ctx.nonnegative
    · have hc : (insert f ({d} : Finset Good)).card ≤ 1 + ({d} : Finset Good).card := by
        simpa [Nat.add_comm] using (Finset.card_insert_le (s := ({d} : Finset Good)) (a := f))
      simpa using hc
    · exact (ctx.nonnegative 1 f).trans hf
    · intro a ha
      rcases Finset.mem_insert.mp ha with e | e
      · rw [e]; exact hf
      · rw [Finset.mem_singleton.mp e]; exact hd
  have raw (d e : Good) (dR : d ∈ R) (eR : e ∈ R) :
      value v 1 ({d,e} : Finset Good) ≤ v 1 z :=
    rBelow _ (Finset.insert_subset dR (Finset.singleton_subset_iff.mpr eR))
  have splitC : ScalarStock R ({c} : Finset Good) {a,b} := by
    have h := scalar_stock_single_erase cR
    have eq : R.erase c = ({a,b} : Finset Good) := by
      ext d
      by_cases he : d = c
      · subst d; simp [r.covers,r.nac.symm,r.nbc.symm]
      · simp [r.covers,Finset.mem_erase,he]
    rwa [eq] at h
  have splitB : ScalarStock R ({b} : Finset Good) {a,c} := by
    have h := scalar_stock_single_erase bR
    have eq : R.erase b = ({a,c} : Finset Good) := by
      ext d
      by_cases he : d = b
      · subst d; simp [r.covers,r.nab.symm,r.nbc]
      · simp [r.covers,Finset.mem_erase,he]
    rwa [eq] at h
  have splitA : ScalarStock R ({b,c} : Finset Good) {a} := by
    have h := scalar_stock_single_erase aR
    have eq : R.erase a = ({b,c} : Finset Good) := by
      ext d
      by_cases he : d = a
      · subst d; simp [r.covers,r.nab,r.nac]
      · simp [r.covers,Finset.mem_erase,he]
    rw [eq] at h
    exact h.symm
  have yzb : v 1 z ≤ v 1 y := ctx.anchor_order
  by_cases hC : v 1 z + v 1 a ≤ v 1 y + v 1 c
  · refine ⟨{c},{a,b},splitC,by simp,by simp [r.nab],?_,?_⟩
    · have pay : v 1 y ≤ value v 1 (insert z ({a,b} : Finset Good)) := by
        obtain ⟨T,ts,tc,feeT⟩ := fee
        rw [cost z a b r.nab ra.2.symm rb.2.symm]
        exact feeT.trans (add_le_add le_rfl (r.top_pair T ts tc))
      exact pairHeads y c _ pay (cv.trans (yzb.trans pay))
    · rw [show insert y ({c} : Finset Good) = {y,c} from rfl,value_physical_pair v 1 rc.1.symm]
      have np : z ∉ ({a,b} : Finset Good) := by simp [ra.2.symm,rb.2.symm]
      refine literal_insert_pair_heads _ _ _ _ (by simp [Finset.card_insert_of_notMem,r.nab]) np
        ((raw a b aR bR).trans (by linarith [ctx.nonnegative 1 a])) ?_
      intro d hd
      rcases Finset.mem_insert.mp hd with e | e
      · rw [e]; exact hC
      · rw [Finset.mem_singleton.mp e]
        linarith [r.ab]
  by_cases hB : v 1 z + v 1 a ≤ v 1 y + v 1 b
  · refine ⟨{b},{a,c},splitB,by simp,by simp [r.nac],?_,?_⟩
    · have pay : v 1 y ≤ value v 1 (insert z ({a,c} : Finset Good)) := by
        rw [cost z a c r.nac ra.2.symm rc.2.symm]
        linarith [lt_of_not_ge hC,ctx.nonnegative 1 c]
      exact pairHeads y b _ pay (bv.trans (yzb.trans pay))
    · rw [show insert y ({b} : Finset Good) = {y,b} from rfl,value_physical_pair v 1 rb.1.symm]
      have np : z ∉ ({a,c} : Finset Good) := by simp [ra.2.symm,rc.2.symm]
      refine literal_insert_pair_heads _ _ _ _ (by simp [Finset.card_insert_of_notMem,r.nac]) np
        ((raw a c aR cR).trans (by linarith [ctx.nonnegative 1 a])) ?_
      intro d hd
      rcases Finset.mem_insert.mp hd with e | e
      · rw [e]; exact hB
      · rw [Finset.mem_singleton.mp e]
        linarith [r.bc,r.ab]
  refine ⟨{b,c},{a},splitA,by simp [r.nbc],by simp,?_,?_⟩
  · rw [show insert z ({a} : Finset Good) = {z,a} from rfl,value_physical_pair v 1 ra.2.symm]
    have ny : y ∉ ({b,c} : Finset Good) := by simp [rb.1.symm,rc.1.symm]
    refine literal_insert_pair_heads _ _ _ _ (by simp [Finset.card_insert_of_notMem,r.nbc]) ny
      ((raw b c bR cR).trans (by linarith [ctx.nonnegative 1 a])) ?_
    intro d hd
    rcases Finset.mem_insert.mp hd with e | e
    · rw [e]; exact (lt_of_not_ge hB).le
    · rw [Finset.mem_singleton.mp e]
      linarith [lt_of_not_ge hB,r.bc]
  · have pay : v 1 z ≤ value v 1 (insert y ({b,c} : Finset Good)) :=
      yzb.trans (atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _))
    exact pairHeads z a _ pay (av.trans pay)

end EFXFourThird

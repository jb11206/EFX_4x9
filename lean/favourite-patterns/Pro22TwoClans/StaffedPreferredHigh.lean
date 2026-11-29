import Pro22TwoClans.StaffedPreferredCommon
import Pro22TwoClans.StaffedHigh

/-!
High-coveted raw-mate staffed recuts from Sections 6 and 7 of the
pinned one-high native-margin proof. The original E bank need only be
paid; the mixed-packet shortcut that needs E-high is not used here.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- The entire actual quartet-head guard entrance in the high-coveted
raw-mate route. A failed A whole-quartet guard creates two scalar native
triples; their chooser is checked for all three physical outcomes. -/
theorem staffed_preferred_mate_high_guard
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hmate : value v 0 E < value v 0 F)
    (hhigh : ∀ a ∈ bankExterior x y E F, v 0 x + v 0 a ≤ value v 0 F)
    (t u w : Good)
    (ht : t ∈ bankExterior x y E F) (hu : u ∈ bankExterior x y E F)
    (hw : w ∈ bankExterior x y E F)
    (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (hO : bankExterior x y E F = {t,u,w})
    (huwA : v 0 w ≤ v 0 u)
    (hlow : value v 1 F ≤ v 1 x + v 1 t)
    (hguard : Buys v 1 ({x,t} : Finset Good) (insert u (insert w E))) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  have hE := h.1
  have hF := h.2.1
  have hd := h.2.2.1
  let O := bankExterior x y E F
  have pure (a : Good) (ha : a ∈ O) : a ∈ pureGoods x y := (Finset.mem_sdiff.mp ha).1
  have notE (a : Good) (ha : a ∈ O) : a ∉ E :=
    fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left F hh)
  have notF (a : Good) (ha : a ∈ O) : a ∉ F :=
    fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right E hh)
  have rankE (a : Good) (ha : a ∈ O) (b : Good) (hb : b ∈ E) : v 0 a ≤ v 0 b :=
    pareto_staffed_atom_ge_spare h (pure a ha) (notE a ha) (notF a ha) hb
  have rankF (a : Good) (ha : a ∈ O) (b : Good) (hb : b ∈ F) : v 1 a ≤ v 1 b :=
    pareto_staffed_atom_ge_spare h.swap (pure a ha) (notF a ha) (notE a ha) hb
  let Q := insert u (insert w E)
  let N : Finset Good := {x,t}
  have htx : t ≠ x := (mem_pureGoods.mp (pure t ht)).1
  have hNc : N.card = 2 := by simp [N,Finset.card_insert_of_notMem,htx.symm]
  have nval (i : Agent) : value v i N = v i x + v i t := by simp [N,value,htx.symm]
  have nfloor (i : Agent) : v i x ≤ value v i N := by rw [nval]; linarith [hn i t]
  have hFN1 : value v 1 F ≤ value v 1 N := by simpa only [nval] using hlow
  have paidF0 : v 0 x ≤ value v 0 F := hE.2.2.trans hmate.le
  have huQ : u ∉ insert w E := by simp [huw,notE u hu]
  have hQc : Q.card = 4 := by
    rw [Finset.card_insert_of_notMem huQ,Finset.card_insert_of_notMem (notE w hw),hE.2.1]
  have hQpure : Q ⊆ pureGoods x y := Finset.insert_subset_iff.mpr
    ⟨pure u hu,Finset.insert_subset_iff.mpr ⟨pure w hw,hE.1⟩⟩
  have hQF : Disjoint Q F := by
    apply Finset.disjoint_left.mpr
    intro a ha haF
    rcases Finset.mem_insert.mp ha with he | he
    · exact notF u hu (he ▸ haF)
    rcases Finset.mem_insert.mp he with he | he
    · exact notF w hw (he ▸ haF)
    · exact Finset.disjoint_left.mp hd he haF
  have hYQ (i : Agent) (hi : i = 2 ∨ i = 3) (T : Finset Good)
      (hT : T ⊆ Q) (hTc : T.card = 2) : value v i T ≤ v i y :=
    (staffed_opposite_disjoint_pair_cap hn hxy hp hno hE hF i hi
      (hT.trans hQpure) hTc (Or.inr (hQF.mono_left hT))).le
  have hQfloor : v 0 x ≤ value v 0 Q := hE.2.2.trans
    (value_subset_monotone hn 0 ((Finset.subset_insert w E).trans (Finset.subset_insert u _)))
  have hstock : Complete (![F,Q,N,{y}] : Agent → Finset Good) :=
    staffed_wide_split_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd ht hu hw htu htw huw hO
  by_cases hFQ : Buys v 0 F Q
  · exact hno (staffed_guarded_quartet_market hn x y hp F Q N hstock
      hF.2.1.le hNc.le hQc paidF0 hF.2.2 hQfloor (nfloor 1) hFQ hguard hYQ)
  let T := insert u E
  let S := insert w F
  have tval (i : Agent) : value v i T = v i u + value v i E :=
    value_insert v i u E (notE u hu)
  have sval (i : Agent) : value v i S = v i w + value v i F :=
    value_insert v i w F (notF w hw)
  have hFT : value v 0 F < value v 0 T := by
    by_contra! hTF
    apply hFQ
    intro a ha
    have hh := native_pair_double_pad_heads 0 (notE u hu) (notE w hw) huw
      (rankE u hu) a ha
    rw [max_eq_left huwA] at hh
    rw [tval] at hTF
    linarith
  have h0TS : Buys v 0 T S := by
    apply head_insert_pair_le 0 hF.2.1 w (notF w hw) (value v 0 T) hFT.le
    intro a ha
    have hax : v 0 a ≤ v 0 x := hp 0 a
    linarith [hax,hhigh w hw,hFT]
  have h0ST : Buys v 0 S T := by
    intro a ha
    have hh := native_pair_pad_heads 0 hE.2.1 u (notE u hu) (rankE u hu) a ha
    rw [sval]
    linarith [hmate,hn 0 w]
  have hT0 : v 0 x ≤ value v 0 T := hE.2.2.trans
    (value_subset_monotone hn 0 (Finset.subset_insert u E))
  have hS0 : v 0 x ≤ value v 0 S := paidF0.trans
    (value_subset_monotone hn 0 (Finset.subset_insert w F))
  have hS1 : v 1 x ≤ value v 1 S := hF.2.2.trans
    (value_subset_monotone hn 1 (Finset.subset_insert w F))
  have hTQ : Q.erase w = T := by
    have hwE := notE w hw
    ext a
    simp only [Q,T,Finset.mem_erase,Finset.mem_insert]
    aesop
  have h1NT : Buys v 1 N T := buys_of_whole_le hn 1 (by
    have hh := hguard w (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    change value v 1 (Q.erase w) ≤ value v 1 N at hh
    simpa only [hTQ] using hh)
  have h1NS : Buys v 1 N S := fun a ha =>
    (native_pair_pad_heads 1 hF.2.1 w (notF w hw) (rankF w hw) a ha).trans hFN1
  have hstock' : Complete (![T,S,N,{y}] : Agent → Finset Good) :=
    staffed_padded_split_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
      ht hu hw htu htw huw hO
  exact hno (scalar_pair_market_from_receipt_guards hn x y (hp 0) (hp 1) (hp 3)
    T S N hstock' (by omega) hT0 hS0 ⟨h0ST,h0TS⟩
    (hS1.trans (le_max_right _ _)) h1NT h1NS
    (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) hu).1
    (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) hw).2)

/-- The raw-E plus one-pad debt exchanges the native banks and meets
both actual nonsteep head gates. Pareto maximality is only used for the
original assignment, never asserted of the exchanged banks. -/
theorem staffed_preferred_mate_high_raw_debt
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hmate : value v 0 E < value v 0 F)
    (hhigh : ∀ a ∈ bankExterior x y E F, v 0 x + v 0 a ≤ value v 0 F)
    (t s : Good) (ht : t ∈ bankExterior x y E F) (hs : s ∈ bankExterior x y E F)
    (hst : s ≠ t)
    (htop : ∀ a ∈ bankExterior x y E F, v 1 a ≤ v 1 t)
    (hlow : value v 1 F ≤ v 1 x + v 1 t)
    (hdebt : v 1 x + v 1 t < value v 1 E + v 1 s) : HasCompleteEFX v := by
  classical
  have hE := h.1
  have hF := h.2.1
  have hd := h.2.2.1
  let O := bankExterior x y E F
  let S := O.erase s
  let Q := insert s E
  let N := insert x S
  have hswap : bankExterior x y F E = O := by simp [bankExterior,O,Finset.union_comm]
  have hEB : value v 1 E ≤ value v 1 F :=
    (pareto_mate_disjoint_pair_cap h hmate hE.1 hE.2.1 hd).le
  have hpE1 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 E :=
    ⟨hE.1,hE.2.1,by change v 1 x ≤ value v 1 E; linarith [htop s hs]⟩
  have hpF0 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 F :=
    ⟨hF.1,hF.2.1,hE.2.2.trans hmate.le⟩
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  have hSc : S.card = 2 := by rw [Finset.card_erase_of_mem hs,hOc]
  have hSO : S ⊆ O := Finset.erase_subset s O
  have hOS : O ⊆ pureGoods x y := fun _ hh => (Finset.mem_sdiff.mp hh).1
  have hxS : x ∉ S := fun hh => (mem_pureGoods.mp (hOS (hSO hh))).1 rfl
  have hsE : s ∉ E := fun hh => (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left F hh)
  have htS : t ∈ S := Finset.mem_erase.mpr ⟨hst.symm,ht⟩
  have hN : v 1 x + v 1 t ≤ value v 1 N := by
    rw [value_insert v 1 x S hxS]
    have htSval : v 1 t ≤ value v 1 S := Finset.single_le_sum (fun a _ => hn 1 a) htS
    linarith
  have hQ : v 1 x + v 1 t ≤ value v 1 Q := by
    rw [value_insert v 1 s E hsE]
    linarith
  have hQN : Buys v 1 Q N :=
    anchor_two_heads_of_margin 1 x (hp 1) hSc hxS (value v 1 Q)
      (fun a ha => by linarith [htop a (hSO ha)])
  have hNQ : Buys v 1 N Q := by
    apply head_insert_pair_le 1 hE.2.1 s hsE (value v 1 N)
    · linarith
    · intro a ha
      have hax : v 1 a ≤ v 1 x := hp 1 a
      linarith [hax,htop s hs]
  refine staffed_high_own_actual_gates hn hxy hp hpF0 hpE1 hd.symm ?_ hmate.le s ?_ ?_ ?_
  · intro a ha
    exact hhigh a (by simpa only [hswap] using ha)
  · simpa only [hswap] using hs
  · simpa only [hswap] using hQN
  · simpa only [hswap] using hNQ

/-- The one-core/two-exterior head debt in the high-coveted route.
Its actual paid B pair creates the new foreign x+b cap. Both final
markets, split at the literal A price x+b, are checked. -/
theorem staffed_preferred_mate_high_core_debt
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hmate : value v 0 E < value v 0 F)
    (hhigh : ∀ c ∈ bankExterior x y E F, v 0 x + v 0 c ≤ value v 0 F)
    (a b t u w : Good) (hab : a ≠ b) (hEeq : E = {a,b})
    (ht : t ∈ bankExterior x y E F) (hu : u ∈ bankExterior x y E F)
    (hw : w ∈ bankExterior x y E F)
    (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (hO : bankExterior x y E F = {t,u,w})
    (htop : ∀ c ∈ bankExterior x y E F, v 1 c ≤ v 1 t)
    (hlow : value v 1 F ≤ v 1 x + v 1 t)
    (hdebt : v 1 x + v 1 t < value v 1 ({a,u,w} : Finset Good))
    (hbsmall : v 1 b ≤ v 1 t) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hE := h.1
  have hF := h.2.1
  have hd := h.2.2.1
  let O := bankExterior x y E F
  have pure (c : Good) (hc : c ∈ O) : c ∈ pureGoods x y := (Finset.mem_sdiff.mp hc).1
  have notE (c : Good) (hc : c ∈ O) : c ∉ E :=
    fun hh => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left F hh)
  have notF (c : Good) (hc : c ∈ O) : c ∉ F :=
    fun hh => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right E hh)
  have ha : a ∈ E := by simp [hEeq]
  have hb : b ∈ E := by simp [hEeq]
  have hau : a ≠ u := fun he => notE u hu (he ▸ ha)
  have haw : a ≠ w := fun he => notE w hw (he ▸ ha)
  have hbu : b ≠ u := fun he => notE u hu (he ▸ hb)
  have hbt : b ≠ t := fun he => notE t ht (he ▸ hb)
  have hbx : b ≠ x := (mem_pureGoods.mp (hE.1 hb)).1
  have htx : t ≠ x := (mem_pureGoods.mp (pure t ht)).1
  let R : Finset Good := {a,u,w}
  let M : Finset Good := {x,b,t}
  let L : Finset Good := {x,b}
  let V := insert t F
  have hRc : R.card = 3 := by
    simp [R,Finset.card_insert_of_notMem,hau,haw,huw]
  have hLc : L.card = 2 := by simp [L,Finset.card_insert_of_notMem,hbx.symm]
  have rvalue (i : Agent) : value v i R = v i a + v i u + v i w := by
    simp [R,value,hau,haw,huw]
    ring
  have mvalue (i : Agent) : value v i M = v i x + v i b + v i t := by
    simp [M,value,hbx.symm,htx.symm,hbt]
    ring
  have lvalue (i : Agent) : value v i L = v i x + v i b := by simp [L,value,hbx.symm]
  have vvalue (i : Agent) : value v i V = v i t + value v i F :=
    value_insert v i t F (notF t ht)
  have mfloor (i : Agent) : v i x ≤ value v i M := by
    rw [mvalue]
    linarith [hn i b,hn i t]
  have lfloor (i : Agent) : v i x ≤ value v i L := by rw [lvalue]; linarith [hn i b]
  have hF0 : v 0 x ≤ value v 0 F := hE.2.2.trans hmate.le
  have vfloor0 : v 0 x ≤ value v 0 V := by rw [vvalue]; linarith [hF0,hn 0 t]
  have hF1 : v 1 x ≤ value v 1 F := hF.2.2
  have vfloor1 : v 1 x ≤ value v 1 V := by rw [vvalue]; linarith [hF1,hn 1 t]
  have rfloor1 : v 1 x ≤ value v 1 R := by linarith [hn 1 t]
  have h0FR : Buys v 0 F R := by
    intro c hc
    have hh := triple_heads_of_two_atom_caps 0 x a u w (hp 0) hau haw huw
      (value v 0 F - v 0 x)
      (by linarith [hhigh u hu]) (by linarith [hhigh w hw]) c hc
    linarith
  have hR1 : HeadBound v 1 R (v 1 x + v 1 t) :=
    triple_heads_of_two_atom_caps 1 x a u w (hp 1) hau haw huw (v 1 t)
      (htop u hu) (htop w hw)
  have hRpure : R ⊆ pureGoods x y := Finset.insert_subset_iff.mpr
    ⟨hE.1 ha,Finset.insert_subset_iff.mpr ⟨pure u hu,Finset.singleton_subset_iff.mpr (pure w hw)⟩⟩
  have hRF : Disjoint R F := by
    apply Finset.disjoint_left.mpr
    intro c hc hcF
    rcases Finset.mem_insert.mp hc with he | hc
    · exact Finset.disjoint_left.mp hd (he.symm ▸ ha) hcF
    rcases Finset.mem_insert.mp hc with he | hc
    · exact notF u hu (he ▸ hcF)
    · exact notF w hw ((Finset.mem_singleton.mp hc) ▸ hcF)
  have hDR : HeadBound v 3 R (v 3 y) := by
    intro c hc
    exact (staffed_opposite_disjoint_pair_cap hn hxy hp hno hE hF 3 (Or.inr rfl)
      ((Finset.erase_subset _ _).trans hRpure)
      (by rw [Finset.card_erase_of_mem hc,hRc])
      (Or.inr (hRF.mono_left (Finset.erase_subset _ _)))).le
  have hstocks := staffed_core_triple_stocks hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
    hab hEeq ht hu hw htu htw huw hO
  by_cases hFL : v 0 x + v 0 b ≤ value v 0 F
  · let T : Finset Good := {a,u}
    have hTc : T.card = 2 := by simp [T,Finset.card_insert_of_notMem,hau]
    have hTpure : T ⊆ pureGoods x y := Finset.insert_subset_iff.mpr
      ⟨hE.1 ha,Finset.singleton_subset_iff.mpr (pure u hu)⟩
    have hTvalue : value v 1 T = v 1 a + v 1 u := by simp [T,value,hau]
    have hpT : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 T := by
      refine ⟨hTpure,hTc,?_⟩
      have hr := hdebt
      change v 1 x + v 1 t < value v 1 R at hr
      rw [rvalue] at hr
      change v 1 x ≤ value v 1 T
      rw [hTvalue]
      linarith [htop w hw]
    have hpF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 F :=
      ⟨hF.1,hF.2.1,hF0⟩
    have hdFT : Disjoint F T := by
      apply Finset.disjoint_left.mpr
      intro c hcF hcT
      rcases Finset.mem_insert.mp hcT with he | hcT
      · exact Finset.disjoint_left.mp hd (he.symm ▸ ha) hcF
      · exact notF u hu ((Finset.mem_singleton.mp hcT) ▸ hcF)
    have hbNew : b ∈ bankExterior x y F T := by
      apply Finset.mem_sdiff.mpr
      refine ⟨hE.1 hb,?_⟩
      intro hc
      rcases Finset.mem_union.mp hc with hbF | hbT
      · exact Finset.disjoint_left.mp hd hb hbF
      · simpa [T,hab.symm,hbu] using hbT
    have hDXb : v 3 x + v 3 b ≤ v 3 y :=
      (staffed_opposite_foreign_pad_cap hn hxy hp hno hpF hpT hdFT
        3 (Or.inr rfl) hbNew).le
    have hbtC : ({b,t} : Finset Good).card = 2 := by
      simp [Finset.card_insert_of_notMem,hbt]
    have hxBT : x ∉ ({b,t} : Finset Good) := by simp [hbx.symm,htx.symm]
    have hBTpure : ({b,t} : Finset Good) ⊆ pureGoods x y :=
      Finset.insert_subset_iff.mpr ⟨hE.1 hb,Finset.singleton_subset_iff.mpr (pure t ht)⟩
    have hDBT : value v 3 ({b,t} : Finset Good) ≤ v 3 y :=
      (staffed_opposite_exterior_pair_cap hn hxy hp hno hE hF hd 3 (Or.inr rfl)
        hBTpure hbtC (by simp) ht).le
    have hDM : HeadBound v 3 M (v 3 y) := by
      apply head_insert_pair_le 3 hbtC x hxBT (v 3 y) hDBT
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hDXb
      · have he := Finset.mem_singleton.mp hc
        subst c
        exact (staffed_opposite_foreign_pad_cap hn hxy hp hno hE hF hd
          3 (Or.inr rfl) ht).le
    have h0FM : Buys v 0 F M := by
      apply anchor_two_heads_of_margin 0 x (hp 0) hbtC hxBT (value v 0 F)
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hFL
      · have he := Finset.mem_singleton.mp hc
        subst c
        exact hhigh t ht
    have h1RM : Buys v 1 R M := by
      have hh : HeadBound v 1 M (v 1 x + v 1 t) := by
        apply anchor_two_heads_of_margin 1 x (hp 1) hbtC hxBT (v 1 x + v 1 t)
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · linarith
        · have he := Finset.mem_singleton.mp hc
          subst c
          exact le_refl _
      exact fun c hc => (hh c hc).trans hdebt.le
    have h1MR : Buys v 1 M R := by
      intro c hc
      have hh := hR1 c hc
      rw [mvalue]
      linarith [hn 1 b]
    exact hno (raw_bank_market hn F R M y hstocks.2 h0FR h0FM
      (buys_pair_from_native_floor hn 0 x (hp 0) (by rw [hF.2.1]) (mfloor 0))
      h1RM h1MR
      (buys_pair_from_native_floor hn 1 x (hp 1) (by rw [hF.2.1]) rfloor1)
      (buys_pair_from_native_floor hn 1 x (hp 1) (by rw [hF.2.1]) (mfloor 1))
      (small_bundle_head_le_favorite v hn 3 y (hp 3) F (by rw [hF.2.1])) hDR hDM)
  · have hFL' : value v 0 F ≤ value v 0 L := by rw [lvalue]; exact (lt_of_not_ge hFL).le
    have h0LR : Buys v 0 L R := buys_mono_receipt h0FR hFL'
    have h0LV : Buys v 0 L V := by
      apply head_insert_pair_le 0 hF.2.1 t (notF t ht) (value v 0 L) hFL'
      intro c hc
      have hcx : v 0 c ≤ v 0 x := hp 0 c
      linarith [hcx,hhigh t ht]
    have h0VR : Buys v 0 V R := buys_mono_receipt h0FR (by
      rw [vvalue]
      linarith [hn 0 t])
    have h1VR : Buys v 1 V R := by
      intro c hc
      have hh := hR1 c hc
      rw [vvalue]
      linarith [hF1]
    have hVhead : HeadBound v 1 V (value v 1 F) :=
      native_pair_pad_heads 1 hF.2.1 t (notF t ht) (fun c hc =>
        pareto_staffed_atom_ge_spare h.swap (pure t ht) (notF t ht) (notE t ht) hc)
    have h1RV : Buys v 1 R V := fun c hc => (hVhead c hc).trans (hlow.trans hdebt.le)
    have h0VL := buys_pair_from_native_floor hn 0 x (hp 0) (by omega : L.card ≤ 2) vfloor0
    have h1VL := buys_pair_from_native_floor hn 1 x (hp 1) (by omega : L.card ≤ 2) vfloor1
    have h1RL := buys_pair_from_native_floor hn 1 x (hp 1) (by omega : L.card ≤ 2) rfloor1
    exact hno (three_packet_market hn R V L y hstocks.1
      (Or.inr ⟨h0LV,h0LR,h1VL,h1VR⟩)
      (Or.inr ⟨h0LR,h0LV,h1RL,h1RV⟩)
      (Or.inr ⟨h0VR,h0VL,h1RV,h1RL⟩) hDR
      (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) ht).2
      (small_bundle_head_le_favorite v hn 3 y (hp 3) L (by omega)))

/-- Complete the high-coveted route after choosing the physical B
maximum. The failed quartet guard is partitioned by its actual deleted
label into a raw-bank debt or a one-core/two-exterior debt. -/
theorem staffed_preferred_mate_high_coveted
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hmate : value v 0 E < value v 0 F)
    (hhigh : ∀ a ∈ bankExterior x y E F, v 0 x + v 0 a ≤ value v 0 F)
    (hlow : ∃ s ∈ bankExterior x y E F,
      value v 1 F ≤ v 1 x + v 1 s) : HasCompleteEFX v := by
  classical
  let O := bankExterior x y E F
  have hE := h.1
  have hF := h.2.1
  have hd := h.2.2.1
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  obtain ⟨t,ht,htop⟩ := Finset.exists_max_image O (v 1) (Finset.card_pos.mp (by omega))
  have hlow' : value v 1 F ≤ v 1 x + v 1 t := by
    obtain ⟨s,hs,hpay⟩ := hlow
    linarith [htop s hs]
  have hrem : (O.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
  obtain ⟨u,huR,huMax⟩ := Finset.exists_max_image (O.erase t) (v 0)
    (Finset.card_pos.mp (by omega))
  have hu : u ∈ O := Finset.mem_of_mem_erase huR
  have htu : t ≠ u := (Finset.mem_erase.mp huR).1.symm
  have hlast : ((O.erase t).erase u).card = 1 := by rw [Finset.card_erase_of_mem huR,hrem]
  obtain ⟨w,hwEq⟩ := Finset.card_eq_one.mp hlast
  have hwLast : w ∈ (O.erase t).erase u := by rw [hwEq]; simp
  have hwR : w ∈ O.erase t := Finset.mem_of_mem_erase hwLast
  have hw : w ∈ O := Finset.mem_of_mem_erase hwR
  have huw : u ≠ w := (Finset.mem_erase.mp hwLast).1.symm
  have htw : t ≠ w := (Finset.mem_erase.mp hwR).1.symm
  have hOeq : O = {t,u,w} := by
    calc
      O = insert t (O.erase t) := (Finset.insert_erase ht).symm
      _ = insert t (insert u ((O.erase t).erase u)) := by rw [Finset.insert_erase huR]
      _ = {t,u,w} := by rw [hwEq]
  let Q := insert u (insert w E)
  let N : Finset Good := {x,t}
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp ht).1).1
  have nval : value v 1 N = v 1 x + v 1 t := by simp [N,value,htx.symm]
  have notE (c : Good) (hc : c ∈ O) : c ∉ E :=
    fun hh => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left F hh)
  have huQ : u ∉ insert w E := by simp [huw,notE u hu]
  have qval : value v 1 Q = v 1 u + v 1 w + value v 1 E := by
    rw [value_insert v 1 u _ huQ,value_insert v 1 w _ (notE w hw)]
    ring
  by_cases hguard : Buys v 1 N Q
  · exact staffed_preferred_mate_high_guard hn hxy hp h hmate hhigh t u w
      ht hu hw htu htw huw hOeq (huMax w hwR) hlow' hguard
  by_cases hraw : value v 1 E + max (v 1 u) (v 1 w) ≤ value v 1 N
  · change ¬ (∀ g ∈ Q, value v 1 (Q.erase g) ≤ value v 1 N) at hguard
    push_neg at hguard
    obtain ⟨b,hbQ,hdebt⟩ := hguard
    have hbu : b ≠ u := by
      intro he
      subst b
      have hh := value_erase v 1 u Q hbQ
      rw [qval] at hh
      linarith [le_max_right (v 1 u) (v 1 w)]
    have hbw : b ≠ w := by
      intro he
      subst b
      have hh := value_erase v 1 w Q hbQ
      rw [qval] at hh
      linarith [le_max_left (v 1 u) (v 1 w)]
    have hb' : b ∈ insert w E := (Finset.mem_insert.mp hbQ).resolve_left hbu
    have hb : b ∈ E := (Finset.mem_insert.mp hb').resolve_left hbw
    have hsmall : v 1 b ≤ v 1 t := by
      have hh := value_erase v 1 b Q hbQ
      rw [qval] at hh
      linarith [le_max_left (v 1 u) (v 1 w),htop w hw]
    have heCard : (E.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb,hE.2.1]
    obtain ⟨a,haEq⟩ := Finset.card_eq_one.mp heCard
    have haR : a ∈ E.erase b := by rw [haEq]; simp
    have ha : a ∈ E := Finset.mem_of_mem_erase haR
    have hab : a ≠ b := (Finset.mem_erase.mp haR).1
    have hEeq : E = {a,b} := by
      have hh := Finset.insert_erase hb
      rw [haEq] at hh
      simpa [Finset.pair_comm] using hh.symm
    have hhead : Q.erase b = ({a,u,w} : Finset Good) := by
      change (insert u (insert w E)).erase b = {a,u,w}
      rw [hEeq]
      ext c
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      aesop
    have hdebt' : v 1 x + v 1 t < value v 1 ({a,u,w} : Finset Good) := by
      simpa only [hhead,nval] using hdebt
    exact staffed_preferred_mate_high_core_debt hn hxy hp h hmate hhigh a b t u w
      hab hEeq ht hu hw htu htw huw hOeq htop hlow' hdebt' hsmall
  · have hraw' : value v 1 N < value v 1 E + max (v 1 u) (v 1 w) := lt_of_not_ge hraw
    by_cases hwu : v 1 w ≤ v 1 u
    · rw [max_eq_left hwu,nval] at hraw'
      exact staffed_preferred_mate_high_raw_debt hn hxy hp h hmate hhigh t u ht hu
        htu.symm htop hlow' hraw'
    · have huw' : v 1 u ≤ v 1 w := (lt_of_not_ge hwu).le
      rw [max_eq_right huw',nval] at hraw'
      exact staffed_preferred_mate_high_raw_debt hn hxy hp h hmate hhigh t w ht hw
        htw.symm htop hlow' hraw'

/-- Entire raw-mate-envy staffed sector when the second native margin
is at most an exterior. The coveted bank is routed by its actual high
margin; the two routes contain all scalar and physical head repairs. -/
theorem staffed_preferred_mate_low_native
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hmate : value v 0 E < value v 0 F)
    (hlow : ∃ s ∈ bankExterior x y E F,
      value v 1 F ≤ v 1 x + v 1 s) : HasCompleteEFX v := by
  classical
  by_cases hhigh : ∀ a ∈ bankExterior x y E F, v 0 x + v 0 a ≤ value v 0 F
  · exact staffed_preferred_mate_high_coveted hn hxy hp h hmate hhigh hlow
  · push_neg at hhigh
    obtain ⟨a,ha,hpay⟩ := hhigh
    exact staffed_preferred_mate_low_coveted hn hxy hp h hmate ⟨a,ha,hpay.le⟩ hlow

end Pro22TwoClans

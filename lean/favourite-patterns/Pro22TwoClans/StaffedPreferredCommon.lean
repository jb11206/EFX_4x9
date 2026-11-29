import Pro22TwoClans.StaffedPreferredMate
import Pro22TwoClans.StaffedQuartet

/-!
The common physical exterior maximum in the preferred-mate staffed route.
The failed padded-bank trials are spent at their original physical values.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

private theorem common_top_market
    {v : Valuation} (hn : Nonnegative v) (P Q N : Finset Good) (y : Good)
    (hc : Complete (![P,Q,N,{y}] : Agent → Finset Good))
    (h0NP : Buys v 0 N P) (h0NQ : Buys v 0 N Q)
    (h1NP : Buys v 1 N P) (h1NQ : Buys v 1 N Q)
    (h0QP : Buys v 0 Q P) (h1QP : Buys v 1 Q P)
    (h0PN : Buys v 0 P N) (h0QN : Buys v 0 Q N) (h1QN : Buys v 1 Q N)
    (hgate : Buys v 0 P Q ∨ (Buys v 1 P Q ∧ Buys v 1 P N))
    (hDP : HeadBound v 3 P (v 3 y)) (hDQ : HeadBound v 3 Q (v 3 y))
    (hDN : HeadBound v 3 N (v 3 y)) : HasCompleteEFX v := by
  apply three_packet_market hn P Q N y hc
  · exact Or.inr ⟨h0NQ,h0NP,h1QN,h1QP⟩
  · rcases hgate with h0PQ | ⟨h1PQ,h1PN⟩
    · exact Or.inl ⟨h0PN,h0PQ,h1NP,h1NQ⟩
    · exact Or.inr ⟨h0NP,h0NQ,h1PN,h1PQ⟩
  · rcases hgate with h0PQ | ⟨h1PQ,h1PN⟩
    · exact Or.inl ⟨h0PQ,h0PN,h1QP,h1QN⟩
    · exact Or.inr ⟨h0QP,h0QN,h1PQ,h1PN⟩
  · exact hDP
  · exact hDQ
  · exact hDN

set_option maxHeartbeats 900000 in
/-- The common-top preferred-mate branch, with all three physical
exterior labels named. This includes both padded trials, the quartet
debt spend, and the final actual three-head market. -/
theorem staffed_preferred_mate_common_top_named
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hmate : value v 0 E < value v 0 F)
    (t u w : Good)
    (ht : t ∈ bankExterior x y E F) (hu : u ∈ bankExterior x y E F)
    (hw : w ∈ bankExterior x y E F)
    (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (hO : bankExterior x y E F = {t,u,w})
    (htop0 : ∀ a ∈ bankExterior x y E F, v 0 a ≤ v 0 t)
    (htop1 : ∀ a ∈ bankExterior x y E F, v 1 a ≤ v 1 t)
    (hcoveted : value v 0 F ≤ v 0 x + v 0 t)
    (hlow : value v 1 F ≤ v 1 x + v 1 t) : HasCompleteEFX v := by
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
  have hEB : value v 1 E ≤ value v 1 F :=
    (pareto_mate_disjoint_pair_cap h hmate hE.1 hE.2.1 hd).le
  have paidF0 : v 0 x ≤ value v 0 F := hE.2.2.trans hmate.le
  let N : Finset Good := {x,t}
  have htx : t ≠ x := (mem_pureGoods.mp (pure t ht)).1
  have nval (i : Agent) : value v i N = v i x + v i t := by simp [N,value,htx.symm]
  have hNc : N.card = 2 := by simp [N,Finset.card_insert_of_notMem,htx.symm]
  have nfloor (i : Agent) : v i x ≤ value v i N := by rw [nval]; linarith [hn i t]
  have hFN0 : value v 0 F ≤ value v 0 N := by simpa only [nval] using hcoveted
  have hFN1 : value v 1 F ≤ value v 1 N := by simpa only [nval] using hlow
  have ehead0 (a : Good) (ha : a ∈ O) :
      HeadBound v 0 (insert a E) (value v 0 E) :=
    native_pair_pad_heads 0 hE.2.1 a (notE a ha) (rankE a ha)
  have fhead1 (a : Good) (ha : a ∈ O) :
      HeadBound v 1 (insert a F) (value v 1 F) :=
    native_pair_pad_heads 1 hF.2.1 a (notF a ha) (rankF a ha)
  have ehead1 (a : Good) (ha : a ∈ O) :
      HeadBound v 1 (insert a E) (value v 1 F) := by
    intro g hg
    have hc : (insert a E).card = 3 := by rw [Finset.card_insert_of_notMem (notE a ha),hE.2.1]
    have hpure : insert a E ⊆ pureGoods x y := Finset.insert_subset_iff.mpr ⟨pure a ha,hE.1⟩
    have hdis : Disjoint ((insert a E).erase g) F := by
      apply Finset.disjoint_left.mpr
      intro b hb hbF
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with he | he
      · exact notF a ha (he ▸ hbF)
      · exact Finset.disjoint_left.mp hd he hbF
    exact (pareto_mate_disjoint_pair_cap h hmate
      ((Finset.erase_subset _ _).trans hpure)
      (by rw [Finset.card_erase_of_mem hg,hc]) hdis).le
  have nbuys (i : Agent) (hi : i = 0 ∨ i = 1) (a : Good) (ha : a ∈ O) :
      Buys v i N (insert a E) ∧ Buys v i N (insert a F) := by
    rcases hi with rfl | rfl
    · constructor
      · exact fun g hg => (ehead0 a ha g hg).trans (hmate.le.trans hFN0)
      · apply head_insert_pair_le 0 hF.2.1 a (notF a ha) (value v 0 N) hFN0
        intro b hb
        rw [nval]
        have hpx : v 0 b ≤ v 0 x := hp 0 b
        linarith [hpx,htop0 a ha]
    · constructor
      · exact fun g hg => (ehead1 a ha g hg).trans hFN1
      · exact fun g hg => (fhead1 a ha g hg).trans hFN1
  have trial (a b : Good) (ha : a ∈ O) (hb : b ∈ O)
      (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) (hO' : O = {t,a,b})
      (hgate : Buys v 0 (insert a E) (insert b F) ∨
        value v 1 F ≤ value v 1 (insert a E)) : False := by
    let P := insert a E
    let Q := insert b F
    have pval (i : Agent) : value v i P = v i a + value v i E :=
      value_insert v i a E (notE a ha)
    have qval (i : Agent) : value v i Q = v i b + value v i F :=
      value_insert v i b F (notF b hb)
    have hE0 : v 0 x ≤ value v 0 E := hE.2.2
    have hF1 : v 1 x ≤ value v 1 F := hF.2.2
    have hP0 : v 0 x ≤ value v 0 P := by rw [pval]; linarith [hE0,hn 0 a]
    have hQ0 : v 0 x ≤ value v 0 Q := by rw [qval]; linarith [paidF0,hn 0 b]
    have hQ1 : v 1 x ≤ value v 1 Q := by rw [qval]; linarith [hF1,hn 1 b]
    have h0QP : Buys v 0 Q P := by
      intro g hg
      have hh := ehead0 a ha g hg
      rw [qval]
      linarith [hmate,hn 0 b]
    have h1QP : Buys v 1 Q P := by
      intro g hg
      have hh := ehead1 a ha g hg
      rw [qval]
      linarith [hn 1 b]
    have hgate' : Buys v 0 P Q ∨ (Buys v 1 P Q ∧ Buys v 1 P N) := by
      rcases hgate with hgate | hgate
      · exact Or.inl hgate
      · exact Or.inr ⟨fun g hg => (fhead1 b hb g hg).trans hgate,
          buys_pair_from_native_floor hn 1 x (hp 1) (by omega) (hF.2.2.trans hgate)⟩
    exact hno (common_top_market hn P Q N y
      (staffed_padded_split_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
        ht ha hb hta htb hab hO')
      (nbuys 0 (Or.inl rfl) a ha).1 (nbuys 0 (Or.inl rfl) b hb).2
      (nbuys 1 (Or.inr rfl) a ha).1 (nbuys 1 (Or.inr rfl) b hb).2
      h0QP h1QP (buys_pair_from_native_floor hn 0 x (hp 0) (by omega) hP0)
      (buys_pair_from_native_floor hn 0 x (hp 0) (by omega) hQ0)
      (buys_pair_from_native_floor hn 1 x (hp 1) (by omega) hQ1) hgate'
      (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) ha).1
      (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) hb).2
      (small_bundle_head_le_favorite v hn 3 y (hp 3) N (by omega)))
  have hO' : O = {t,w,u} := by
    change bankExterior x y E F = _
    rw [hO]; ext a; simp [or_left_comm,or_assoc,or_comm]
  have hEuB : value v 1 E + v 1 u < value v 1 F := by
    by_contra! hge
    apply trial u w hu hw htu htw huw hO (Or.inr ?_)
    rw [value_insert v 1 u E (notE u hu)]
    linarith
  have hEwB : value v 1 E + v 1 w < value v 1 F := by
    by_contra! hge
    apply trial w u hw hu htw htu huw.symm hO' (Or.inr ?_)
    rw [value_insert v 1 w E (notE w hw)]
    linarith
  have hAmax : value v 0 E + max (v 0 u) (v 0 w) < value v 0 F := by
    by_cases huw0 : v 0 w ≤ v 0 u
    · rw [max_eq_left huw0]
      by_contra! hge
      apply trial u w hu hw htu htw huw hO (Or.inl ?_)
      apply head_insert_pair_le 0 hF.2.1 w (notF w hw) (value v 0 (insert u E))
      · rw [value_insert v 0 u E (notE u hu)]; linarith
      · intro a ha
        rw [value_insert v 0 u E (notE u hu)]
        linarith [hp 0 a,hE.2.2]
    · have huw0' : v 0 u ≤ v 0 w := (lt_of_not_ge huw0).le
      rw [max_eq_right huw0']
      by_contra! hge
      apply trial w u hw hu htw htu huw.symm hO' (Or.inl ?_)
      apply head_insert_pair_le 0 hF.2.1 u (notF u hu) (value v 0 (insert w E))
      · rw [value_insert v 0 w E (notE w hw)]; linarith
      · intro a ha
        rw [value_insert v 0 w E (notE w hw)]
        linarith [hp 0 a,hE.2.2]
  let Q := insert u (insert w E)
  have huQ : u ∉ insert w E := by simp [huw,notE u hu]
  have hQc : Q.card = 4 := by
    rw [Finset.card_insert_of_notMem huQ,Finset.card_insert_of_notMem (notE w hw),hE.2.1]
  have qval (i : Agent) : value v i Q = v i u + v i w + value v i E := by
    rw [value_insert v i u _ huQ,value_insert v i w _ (notE w hw)]
    ring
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
  have h0FQ : Buys v 0 F Q := fun a ha =>
    (native_pair_double_pad_heads 0 (notE u hu) (notE w hw) huw (rankE u hu) a ha).trans hAmax.le
  have hE0 : v 0 x ≤ value v 0 E := hE.2.2
  have hF1 : v 1 x ≤ value v 1 F := hF.2.2
  have hQfloor : v 0 x ≤ value v 0 Q := by rw [qval]; linarith [hE0,hn 0 u,hn 0 w]
  have hstock : Complete (![F,Q,N,{y}] : Agent → Finset Good) :=
    staffed_wide_split_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd ht hu hw htu htw huw hO
  by_cases h1NQ : Buys v 1 N Q
  · exact hno (staffed_guarded_quartet_market hn x y hp F Q N hstock
      hF.2.1.le hNc.le hQc paidF0 hF.2.2 hQfloor (nfloor 1) h0FQ h1NQ hYQ)
  change ¬ (∀ g ∈ Q, value v 1 (Q.erase g) ≤ value v 1 N) at h1NQ
  push_neg at h1NQ
  obtain ⟨b,hbQ,hdebt⟩ := h1NQ
  have hbu : b ≠ u := by
    intro he
    subst b
    have he := value_erase v 1 u Q hbQ
    rw [qval] at he
    linarith [hEwB,hFN1]
  have hbw : b ≠ w := by
    intro he
    subst b
    have he := value_erase v 1 w Q hbQ
    rw [qval] at he
    linarith [hEuB,hFN1]
  have hb' : b ∈ insert w E := (Finset.mem_insert.mp hbQ).resolve_left hbu
  have hb : b ∈ E := (Finset.mem_insert.mp hb').resolve_left hbw
  have hrem : (E.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb,hE.2.1]
  obtain ⟨a,haeq⟩ := Finset.card_eq_one.mp hrem
  have haR : a ∈ E.erase b := by rw [haeq]; simp
  have ha : a ∈ E := Finset.mem_of_mem_erase haR
  have hab : a ≠ b := (Finset.mem_erase.mp haR).1
  have hEeq : E = {a,b} := by
    have hh := Finset.insert_erase hb
    rw [haeq] at hh
    simpa [Finset.pair_comm] using hh.symm
  let R : Finset Good := {a,u,w}
  let V := insert t F
  let L : Finset Good := {x,b}
  have hau : a ≠ u := fun he => notE u hu (he ▸ ha)
  have haw : a ≠ w := fun he => notE w hw (he ▸ ha)
  have hbx : b ≠ x := (mem_pureGoods.mp (hE.1 hb)).1
  have hax : a ≠ x := (mem_pureGoods.mp (hE.1 ha)).1
  have hRhead : Q.erase b = R := by
    change (insert u (insert w E)).erase b = {a,u,w}
    rw [hEeq]
    ext c
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hRc : R.card = 3 := by rw [← hRhead,Finset.card_erase_of_mem hbQ,hQc]
  have hLc : L.card = 2 := by simp [L,Finset.card_insert_of_notMem,hbx.symm]
  have rpaid : value v 1 N < value v 1 R := by simpa only [hRhead] using hdebt
  have lval (i : Agent) : value v i L = v i x + v i b := by simp [L,value,hbx.symm]
  have vval (i : Agent) : value v i V = v i t + value v i F :=
    value_insert v i t F (notF t ht)
  have lfloor (i : Agent) : v i x ≤ value v i L := by rw [lval]; linarith [hn i b]
  have vfloor0 : v 0 x ≤ value v 0 V := by rw [vval]; linarith [paidF0,hn 0 t]
  have vfloor1 : v 1 x ≤ value v 1 V := by rw [vval]; linarith [hF1,hn 1 t]
  have rfloor1 : v 1 x ≤ value v 1 R := (nfloor 1).trans rpaid.le
  have hstock' : Complete (![R,V,L,{y}] : Agent → Finset Good) := by
    have htN : t ∈ N := by simp [N]
    have first := complete_move_middle_atom (complete_swap_first hstock) htN
    have nrest : N.erase t = {x} := by
      change (insert x ({t} : Finset Good)).erase t = {x}
      rw [Finset.erase_insert_of_ne htx.symm,Finset.erase_singleton,Finset.insert_empty]
    rw [nrest] at first
    have second := complete_move_middle_atom (complete_cycle_three first) hbQ
    have third := complete_cycle_three (complete_cycle_three second)
    change Complete (![R,insert t F,{x,b},{y}] : Agent → Finset Good)
    simpa only [hRhead,Finset.pair_comm b x] using third
  have rheads (i : Agent) (f : Good) (hfi : Favorite v i f) (z : ℝ)
      (huZ : v i u ≤ z) (hwZ : v i w ≤ z) :
      HeadBound v i R (v i f + z) := by
    have hcuw : ({u,w} : Finset Good).card = 2 := by
      simp [Finset.card_insert_of_notMem,huw]
    have haUw : a ∉ ({u,w} : Finset Good) := by simp [hau,haw]
    apply head_insert_pair_le i hcuw a haUw (v i f + z)
    · have hpair := pair_value_le_favorite_add i f hfi hcuw z (by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact huZ
        · have he := Finset.mem_singleton.mp hc
          simpa only [he] using hwZ)
      exact hpair
    · intro c hc
      have hcZ : v i c ≤ z := by
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact huZ
        · have he := Finset.mem_singleton.mp hc
          simpa only [he] using hwZ
      linarith [hfi a]
  have h0LR : Buys v 0 L R := by
    change HeadBound v 0 R (value v 0 L)
    rw [lval]
    exact rheads 0 x (hp 0) (v 0 b) (rankE u hu b hb) (rankE w hw b hb)
  have h0LV : Buys v 0 L V := by
    apply head_insert_pair_le 0 hF.2.1 t (notF t ht) (value v 0 L)
    · rw [lval]
      linarith [rankE t ht b hb,hcoveted]
    · intro c hc
      rw [lval]
      have hcx : v 0 c ≤ v 0 x := hp 0 c
      linarith [hcx,rankE t ht b hb]
  have h0VR : Buys v 0 V R := by
    intro c hc
    have hh := rheads 0 x (hp 0) (max (v 0 u) (v 0 w))
      (le_max_left _ _) (le_max_right _ _) c hc
    rw [vval]
    linarith [hAmax,hE0,hn 0 t]
  have h1VR : Buys v 1 V R := by
    intro c hc
    have hh := rheads 1 x (hp 1) (v 1 t) (htop1 u hu) (htop1 w hw) c hc
    rw [vval]
    linarith [hF.2.2]
  have h1RV : Buys v 1 R V := fun c hc =>
    (fhead1 t ht c hc).trans (hFN1.trans rpaid.le)
  have h0VL := buys_pair_from_native_floor hn 0 x (hp 0) (by omega : L.card ≤ 2) vfloor0
  have h1VL := buys_pair_from_native_floor hn 1 x (hp 1) (by omega : L.card ≤ 2) vfloor1
  have h1RL := buys_pair_from_native_floor hn 1 x (hp 1) (by omega : L.card ≤ 2) rfloor1
  have hDR : HeadBound v 3 R (v 3 y) := by
    intro c hc
    apply hYQ 3 (Or.inr rfl) (R.erase c)
    · rw [← hRhead]
      exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    · rw [Finset.card_erase_of_mem hc,hRc]
  have hDV : HeadBound v 3 V (v 3 y) :=
    (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) ht).2
  have hDL : HeadBound v 3 L (v 3 y) :=
    small_bundle_head_le_favorite v hn 3 y (hp 3) L (by omega)
  exact hno (three_packet_market hn R V L y hstock'
    (Or.inr ⟨h0LV,h0LR,h1VL,h1VR⟩)
    (Or.inr ⟨h0LR,h0LV,h1RL,h1RV⟩)
    (Or.inr ⟨h0VR,h0VL,h1RV,h1RL⟩) hDR hDV hDL)

/-- Entire low-coveted preferred-mate staffed sector. Physical maxima
may coincide or differ and may be tied: both actual branches are proved.
The hypotheses say that the coveted row-0 bank and native row-1 bank
are funded by their respective x-plus-exterior maxima. -/
theorem staffed_preferred_mate_low_coveted
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hmate : value v 0 E < value v 0 F)
    (hcoveted : ∃ t ∈ bankExterior x y E F,
      value v 0 F ≤ v 0 x + v 0 t)
    (hlow : ∃ s ∈ bankExterior x y E F,
      value v 1 F ≤ v 1 x + v 1 s) : HasCompleteEFX v := by
  classical
  let O := bankExterior x y E F
  have hOc : O.card = 3 :=
    staffed_exterior_card hxy h.1.1 h.2.1.1 h.1.2.1 h.2.1.2.1 h.2.2.1
  have hOne : O.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t,ht,htop⟩ := Finset.exists_max_image O (v 0) hOne
  obtain ⟨s,hs,hstop⟩ := Finset.exists_max_image O (v 1) hOne
  have hcoveted' : value v 0 F ≤ v 0 x + v 0 t := by
    obtain ⟨a,ha,hpay⟩ := hcoveted
    linarith [htop a ha]
  have hlow' : value v 1 F ≤ v 1 x + v 1 s := by
    obtain ⟨a,ha,hpay⟩ := hlow
    linarith [hstop a ha]
  by_cases hts : t = s
  · subst s
    have hrem : (O.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
    obtain ⟨u,w,huw,hew⟩ := Finset.card_eq_two.mp hrem
    have huR : u ∈ O.erase t := by rw [hew]; simp
    have hwR : w ∈ O.erase t := by rw [hew]; simp
    have hu := Finset.mem_of_mem_erase huR
    have hw := Finset.mem_of_mem_erase hwR
    have htu : t ≠ u := (Finset.mem_erase.mp huR).1.symm
    have htw : t ≠ w := (Finset.mem_erase.mp hwR).1.symm
    have hOeq : O = {t,u,w} := by
      calc
        O = insert t (O.erase t) := (Finset.insert_erase ht).symm
        _ = {t,u,w} := by rw [hew]
    exact staffed_preferred_mate_common_top_named hn hxy hp h hmate t u w
      ht hu hw htu htw huw hOeq htop hstop hcoveted' hlow'
  · exact staffed_preferred_mate_distinct_tops hn hxy hp h hmate t s ht hs hts
      htop hstop hcoveted' hlow'

end Pro22TwoClans

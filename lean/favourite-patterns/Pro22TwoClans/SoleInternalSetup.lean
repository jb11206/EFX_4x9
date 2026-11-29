import Pro22TwoClans.PairCaps
import Pro22TwoClans.StaffedSetup

/-!
The maximal eligible pair entrance in the pinned sole-internally-matched
route.  The native cutter is row 0, its mate is row 1, and the opposite
clan consists of rows 2 and 3.  All sets contain physical Fin 9 labels.
                                                
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SoleInternal

def residual (x y : Good) (E : Finset Good) : Finset Good := pureGoods x y \ E

def outside (x y : Good) (E F : Finset Good) : Finset Good := residual x y E \ F

def Eligible (v : Valuation) (x y : Good) (E : Finset Good) : Prop :=
  NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E ∧
    ∃ F : Finset Good,
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 F ∧ Disjoint E F

structure Context (v : Valuation) (x y : Good) (E F : Finset Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  noCross : ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y)
  sole : ∀ i, i ≠ 0 → ¬ OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i
  noComplete : ¬ HasCompleteEFX v
  paidE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E
  paidF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 F
  disjoint : Disjoint E F
  maximum : ∀ P : Finset Good, Eligible v x y P → value v 0 P ≤ value v 0 E
  companionTop : PairCaps.TopSet v 0 (residual x y E) 2 F

theorem choose_context
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hcross : ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y))
    (hsole : ∀ i, i ≠ 0 → ¬ OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i)
    (hno : ¬ HasCompleteEFX v)
    (hown : OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) 0) :
    ∃ E F : Finset Good, Context v x y E F := by
  classical
  obtain ⟨E₀,F₀,hE₀,hF₀,hd₀⟩ := hown
  let A := (Finset.univ : Finset (Finset Good)).filter (Eligible v x y)
  have memA (T : Finset Good) : T ∈ A ↔ Eligible v x y T := by simp [A]
  have hA : A.Nonempty := ⟨E₀,(memA E₀).mpr ⟨hE₀,F₀,hF₀,hd₀⟩⟩
  obtain ⟨E,hE,hmax⟩ := Finset.exists_max_image A (value v 0) hA
  obtain ⟨hEp,C,hCp,hEC⟩ := (memA E).mp hE
  have hR : (residual x y E).card = 5 := by
    rw [residual,Finset.card_sdiff_of_subset hEp.1,pureGoods_card hxy,hEp.2.1]
  obtain ⟨F,hF⟩ := PairCaps.exists_top_set hn 0 (residual x y E) 2 (by rw [hR]; decide)
  have hCR : C ⊆ residual x y E := by
    intro g hg
    exact Finset.mem_sdiff.mpr ⟨hCp.1 hg,fun he => Finset.disjoint_left.mp hEC he hg⟩
  have hFp : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 F :=
    ⟨fun _ hg => (Finset.mem_sdiff.mp (hF.subset hg)).1,hF.card,
      hCp.2.2.trans (hF.maximum C hCR hCp.2.1.le)⟩
  have hEF : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    exact (Finset.mem_sdiff.mp (hF.subset hg')).2 hg
  exact ⟨E,F,hn,hxy,hp,hcross,hsole,hno,hEp,hFp,hEF,
    fun P hP => hmax P ((memA P).mpr hP),hF⟩

theorem Context.residual_card
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F) :
    (residual x y E).card = 5 := by
  rw [residual,Finset.card_sdiff_of_subset h.paidE.1,pureGoods_card h.distinct,h.paidE.2.1]

theorem Context.outside_card
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F) :
    (outside x y E F).card = 3 := by
  rw [outside,Finset.card_sdiff_of_subset h.companionTop.subset,h.residual_card,
    h.paidF.2.1]

theorem Context.residual_pure
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F) :
    residual x y E ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp hg).1

theorem Context.outside_pure
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F) :
    outside x y E F ⊆ pureGoods x y := fun _ hg =>
      h.residual_pure (Finset.mem_sdiff.mp hg).1

theorem Context.residual_disjoint
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F) :
    Disjoint E (residual x y E) := by
  apply Finset.disjoint_left.mpr
  exact fun _ hg hg' => (Finset.mem_sdiff.mp hg').2 hg

theorem disjoint_pair_cap_other
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (i : Agent) (hi : i ≠ 0) {P : Finset Good}
    (hP : P ⊆ pureGoods x y) (hcP : P.card = 2) (hd : Disjoint E P) :
    value v i P < v i (twoClanAnchors x y i) := by
  by_contra! hpay
  exact h.noCross ⟨0,i,hi.symm,E,P,h.paidE,⟨hP,hcP,hpay⟩,hd⟩

theorem disjoint_pair_cap_cutter
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {P : Finset Good} (hP : P ⊆ pureGoods x y) (hcP : P.card = 2)
    (hd : Disjoint E P) : value v 0 P ≤ value v 0 E := by
  by_cases hpay : v 0 x ≤ value v 0 P
  · exact h.maximum P ⟨⟨hP,hcP,hpay⟩,E,h.paidE,hd.symm⟩
  · exact (lt_of_not_ge hpay).le.trans h.paidE.2.2

theorem residual_pair_caps
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {P : Finset Good} (hP : P ⊆ residual x y E) (hcP : P.card ≤ 2) :
    value v 0 P ≤ value v 0 E ∧
      ∀ i, i ≠ 0 → value v i P ≤ v i (twoClanAnchors x y i) := by
  obtain ⟨Q,hPQ,hQR,hQc⟩ := Finset.exists_subsuperset_card_eq hP hcP
    (show 2 ≤ (residual x y E).card by rw [h.residual_card]; decide)
  have hd : Disjoint E Q := h.residual_disjoint.mono_right hQR
  have hQp := hQR.trans h.residual_pure
  constructor
  · exact (value_subset_monotone h.nonnegative 0 hPQ).trans
      (disjoint_pair_cap_cutter h hQp hQc hd)
  · intro i hi
    exact (value_subset_monotone h.nonnegative i hPQ).trans
      (disjoint_pair_cap_other h i hi hQp hQc hd).le

theorem residual_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {P : Finset Good} (hP : P ⊆ residual x y E) (hcP : P.card ≤ 3) :
    HeadBound v 0 P (value v 0 E) ∧
      ∀ i, i ≠ 0 → HeadBound v i P (v i (twoClanAnchors x y i)) := by
  have hc (g : Good) (hg : g ∈ P) : (P.erase g).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hg]
    omega
  constructor
  · intro g hg
    exact (residual_pair_caps h ((Finset.erase_subset _ _).trans hP) (hc g hg)).1
  · intro i hi g hg
    exact (residual_pair_caps h ((Finset.erase_subset _ _).trans hP) (hc g hg)).2 i hi

theorem raw_E_cap_other
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (i : Agent) (hi : i ≠ 0) : value v i E < v i (twoClanAnchors x y i) := by
  by_contra! hpay
  exact h.noCross ⟨0,i,hi.symm,F,E,h.paidF,⟨h.paidE.1,h.paidE.2.1,hpay⟩,h.disjoint.symm⟩

theorem paid_pair_core_other
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (i : Agent) (hi : i ≠ 0) {P : Finset Good}
    (hP : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P) : P ⊆ E ∪ F := by
  have meetE : ¬ Disjoint E P := fun hd => h.noCross ⟨0,i,hi.symm,E,P,h.paidE,hP,hd⟩
  have meetF : ¬ Disjoint F P := fun hd => h.noCross ⟨0,i,hi.symm,F,P,h.paidF,hP,hd⟩
  obtain ⟨a,ha,haP⟩ := Finset.not_disjoint_iff.mp meetE
  obtain ⟨b,hb,hbP⟩ := Finset.not_disjoint_iff.mp meetF
  have hab : a ≠ b := fun he => Finset.disjoint_left.mp h.disjoint ha (he.symm ▸ hb)
  have heq : P = {a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨haP,Finset.singleton_subset_iff.mpr hbP⟩)
    simp [Finset.card_insert_of_notMem,hab,hP.2.1]
  rw [heq]
  exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left F ha,
    Finset.singleton_subset_iff.mpr (Finset.mem_union_right E hb)⟩

theorem exterior_pair_cap_other
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (i : Agent) (hi : i ≠ 0) {P : Finset Good}
    (hP : P ⊆ pureGoods x y) (hcP : P.card = 2)
    {t : Good} (ht : t ∈ P) (htO : t ∈ outside x y E F) :
    value v i P < v i (twoClanAnchors x y i) := by
  by_contra! hpay
  have hcore := paid_pair_core_other h i hi ⟨hP,hcP,hpay⟩ ht
  rcases Finset.mem_union.mp hcore with he | hf
  · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp htO).1).2 he
  · exact (Finset.mem_sdiff.mp htO).2 hf

/-- Native eligibility fixes both physical E atoms above every original exterior. -/
theorem exterior_below_E
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {t a : Good} (ht : t ∈ outside x y E F) (ha : a ∈ E) : v 0 t ≤ v 0 a := by
  have htE : t ∉ E := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht).1).2
  have htF : t ∉ F := (Finset.mem_sdiff.mp ht).2
  have htP := h.outside_pure ht
  let U := insert t (E.erase a)
  have htEr : t ∉ E.erase a := fun hh => htE (Finset.mem_of_mem_erase hh)
  have hUc : U.card = 2 := by
    rw [Finset.card_insert_of_notMem htEr,Finset.card_erase_of_mem ha,h.paidE.2.1]
  have hUp : U ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨htP,(Finset.erase_subset _ _).trans h.paidE.1⟩
  have hUF : Disjoint U F := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg with he | he
    · exact htF (he ▸ hg')
    · exact Finset.disjoint_left.mp h.disjoint (Finset.mem_of_mem_erase he) hg'
  by_contra! hbad
  have hv : value v 0 E < value v 0 U := by
    have ho := value_erase v 0 a E ha
    have hn := value_insert v 0 t (E.erase a) htEr
    change value v 0 E < value v 0 (insert t (E.erase a))
    linarith
  have hpaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 U :=
    ⟨hUp,hUc,h.paidE.2.2.trans hv.le⟩
  exact (not_lt_of_ge (h.maximum U ⟨hpaid,F,h.paidF,hUF⟩)) hv

theorem exterior_below_F
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {t a : Good} (ht : t ∈ outside x y E F) (ha : a ∈ F) : v 0 t ≤ v 0 a :=
  h.companionTop.exchange ha (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2

theorem E_padded_heads
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {t : Good} (ht : t ∈ outside x y E F) :
    HeadBound v 0 (insert t E) (value v 0 E) ∧
      ∀ i, i ≠ 0 → HeadBound v i (insert t E) (v i (twoClanAnchors x y i)) := by
  have htE : t ∉ E := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht).1).2
  constructor
  · exact native_pair_pad_heads 0 h.paidE.2.1 t htE
      (fun a ha => exterior_below_E h ht ha)
  · intro i hi
    apply head_insert_pair_le i h.paidE.2.1 t htE _ (raw_E_cap_other h i hi).le
    intro a ha
    have hta : t ≠ a := fun he => htE (he.symm ▸ ha)
    have hp : ({t,a} : Finset Good) ⊆ pureGoods x y :=
      Finset.insert_subset_iff.mpr ⟨h.outside_pure ht,Finset.singleton_subset_iff.mpr (h.paidE.1 ha)⟩
    have hc : ({t,a} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,hta]
    simpa [value,hta] using (exterior_pair_cap_other h i hi hp hc
      (Finset.mem_insert_self t {a}) ht).le

/-- A paid pair at any row other than the sole internal cutter prices
every disjoint pure pair strictly below every native floor, including its own. -/
theorem noncutter_paid_pair_disjoint_caps
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {i : Agent} (hi : i ≠ 0) {P : Finset Good}
    (hP : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P)
    {Q : Finset Good} (hQ : Q ⊆ pureGoods x y) (hcQ : Q.card = 2)
    (hd : Disjoint P Q) (j : Agent) : value v j Q < v j (twoClanAnchors x y j) := by
  by_contra! hpay
  have hQp : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j Q := ⟨hQ,hcQ,hpay⟩
  by_cases hij : i = j
  · subst j
    exact h.sole i hi ⟨P,Q,hP,hQp,hd⟩
  · exact h.noCross ⟨i,j,hij,P,Q,hP,hQp,hd⟩

theorem Context.swapY
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F) :
    Context (fun i g => v (Equiv.swap 2 3 i) g) x y E F := by
  let e : Equiv.Perm Agent := Equiv.swap 2 3
  have hn (i : Agent) : twoClanAnchors x y (e i) = twoClanAnchors x y i := by
    fin_cases i <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
  have hp (i : Agent) (P : Finset Good) :
      NativePaidPair (fun i g => v (e i) g) (twoClanAnchors x y) (pureGoods x y) i P ↔
        NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (e i) P := by
    simp only [NativePaidPair,hn,value]
  have he0 : e 0 = 0 := by simp [e,Equiv.swap_apply_def]
  have ht'' : PairCaps.TopSet (fun i g => v (e i) g) 0 (residual x y E) 2 F := by
    refine ⟨h.companionTop.subset,h.companionTop.card,?_⟩
    intro P hP hc
    change value v (e 0) P ≤ value v (e 0) F
    rw [he0]
    exact h.companionTop.maximum P hP hc
  have hpe : NativePaidPair (fun i g => v (e i) g) (twoClanAnchors x y) (pureGoods x y) 0 E :=
    (hp 0 E).mpr (by rw [he0]; exact h.paidE)
  have hpf : NativePaidPair (fun i g => v (e i) g) (twoClanAnchors x y) (pureGoods x y) 0 F :=
    (hp 0 F).mpr (by rw [he0]; exact h.paidF)
  refine ⟨fun i g => h.nonnegative (e i) g,h.distinct,?_,?_,?_,?_,
    hpe,hpf,h.disjoint,?_,ht''⟩
  · intro i g
    have hh := h.favorite (e i) g
    simpa only [hn] using hh
  · rintro ⟨i,j,hij,P,Q,hP,hQ,hPQ⟩
    exact h.noCross ⟨e i,e j,fun he => hij (e.injective he),P,Q,
      (hp i P).mp hP,(hp j Q).mp hQ,hPQ⟩
  · intro i hi hown
    obtain ⟨P,Q,hP,hQ,hPQ⟩ := hown
    have hi' : e i ≠ 0 := by
      intro he
      exact hi (e.injective (he.trans he0.symm))
    exact h.sole (e i) hi' ⟨P,Q,(hp i P).mp hP,(hp i Q).mp hQ,hPQ⟩
  · exact fun hh => h.noComplete (unpermute_rows_complete_efx e hh)
  · intro P hP
    obtain ⟨hP0,Q,hQ,hd⟩ := hP
    change value v (e 0) P ≤ value v (e 0) E
    rw [he0]
    have hpP := (hp 0 P).mp hP0
    have hpQ := (hp 0 Q).mp hQ
    rw [he0] at hpP hpQ
    exact h.maximum P ⟨hpP,Q,hpQ,hd⟩

end SoleInternal

end Pro22TwoClans

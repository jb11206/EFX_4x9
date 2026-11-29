import Pro22TwoClans.StaffedCommonCut

/-!
The dominant physical receipt terminal of the common-order staffed route.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem CommonCrossedContext.outside_erase_top
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) :
    (bankExterior x y E F).erase t = ({s,r} : Finset Good) := by
  rw [h.base.outside_eq]
  ext c
  simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  have hts := h.base.top_mate
  have htr := h.base.top_last
  aesop

theorem CommonCrossedContext.outside_erase_mate
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b) :
    (bankExterior x y E F).erase s = ({t,r} : Finset Good) := by
  rw [h.base.outside_eq]
  ext c
  simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  have hts := h.base.top_mate
  have hsr := h.base.mate_last
  aesop

/-- A dominant physical spare b is assigned with the two remaining
exteriors. Its native neighbors buy every literal pair head. -/
theorem staffed_common_dominant_spare
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b)
    (hbx : v 2 x ≤ v 2 b) (hG : value v 2 (commonBank e s) < v 2 b)
    (hF : value v 2 (insert t F) < v 2 b) : HasCompleteEFX v := by
  classical
  by_contra hno
  let N : Finset Good := {x,e}
  let W := insert t F
  let C : Finset Good := {b,s,r}
  let M : Finset Good := {x,s,r}
  have hxe : x ≠ e := (mem_pureGoods.mp (h.base.pareto.1.1 h.offender_mem)).1.symm
  have hxb : x ≠ b := (mem_pureGoods.mp (h.base.pareto.1.1 h.spare_mem)).1.symm
  have hxs : x ≠ s := (mem_pureGoods.mp (h.base.pure h.base.mate_mem)).1.symm
  have hxr : x ≠ r := (mem_pureGoods.mp (h.base.pure h.base.last_mem)).1.symm
  have hbs : b ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.spare_mem)
  have hbr : b ≠ r := fun hh => h.base.not_left h.base.last_mem (hh ▸ h.spare_mem)
  have hes : e ≠ s := fun hh => h.base.not_left h.base.mate_mem (hh ▸ h.offender_mem)
  have her : e ≠ r := fun hh => h.base.not_left h.base.last_mem (hh ▸ h.offender_mem)
  have hNc : N.card = 2 := by simp [N,Finset.card_insert_of_notMem,hxe]
  have hCc : C.card = 3 := by simp [C,Finset.card_insert_of_notMem,hbs,hbr,h.base.mate_last]
  have hNv (i : Agent) : value v i N = v i x + v i e := by simp [N,value,hxe]
  have hNfloor (i : Agent) : v i x ≤ value v i N := by rw [hNv]; linarith [h.base.nonnegative i e]
  have hstock : Complete (![N,W,C,{y}] : Agent → Finset Good) := by
    have old : Complete (![M,W,E,{y}] : Agent → Finset Good) := by
      simpa only [h.outside_erase_top] using h.base.raw_left_stock h.base.top_mem
    have hd := complete_row_disjoint old (by decide : (0 : Agent) ≠ 2)
    have hold : ScalarStock (M ∪ E) M E := ⟨hd,rfl⟩
    have hnew : ScalarStock (M ∪ E) N C := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro c hc hc'
        simp only [N,C,Finset.mem_insert,Finset.mem_singleton] at hc hc'
        have heb := h.left_distinct
        aesop
      · rw [h.left_eq]
        ext c
        simp only [M,N,C,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
        aesop
    exact complete_recut_first_third old hold hnew
  have hWfloor : v 1 x ≤ value v 1 W := h.base.pareto.2.1.2.2.trans
    (value_subset_monotone h.base.nonnegative 1 (Finset.subset_insert _ _))
  have h0NW : Buys v 0 N W := by
    apply head_insert_pair_le 0 h.base.pareto.2.1.2.1 t (h.base.not_right h.base.top_mem) _
    · rw [hNv]
      have hown := h.base.own0
      rw [show value v 0 E = v 0 e + v 0 b by
        rw [h.left_eq]; simp only [value,Finset.sum_pair h.left_distinct]] at hown
      linarith [show v 0 b ≤ v 0 x from h.base.favorite 0 b]
    · intro f hf
      rw [hNv]
      linarith [show v 0 f ≤ v 0 x from h.base.favorite 0 f,h.base.left_rank h.base.top_mem h.offender_mem]
  have h0NC : Buys v 0 N C := by
    change HeadBound v 0 C (value v 0 N)
    rw [hNv]
    exact triple_heads_of_two_atom_caps 0 x b s r (h.base.favorite 0) hbs hbr h.base.mate_last (v 0 e)
      (h.base.left_rank h.base.mate_mem h.offender_mem) (h.base.left_rank h.base.last_mem h.offender_mem)
  have hFtwice : 2 * v 1 s ≤ value v 1 F := by
    obtain ⟨f,g,hfg,hFeq⟩ := Finset.card_eq_two.mp h.base.pareto.2.1.2.1
    have hf : f ∈ F := by simp [hFeq]
    have hg : g ∈ F := by simp [hFeq]
    rw [hFeq]
    simp only [value,Finset.sum_pair hfg]
    linarith [h.base.right_rank h.base.mate_mem hf,h.base.right_rank h.base.mate_mem hg]
  have h1WC : Buys v 1 W C := by
    have hpairc : ({s,r} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,h.base.mate_last]
    have hbPair : b ∉ ({s,r} : Finset Good) := by simp [hbs,hbr]
    have hCF : HeadBound v 1 C (value v 1 F) := by
      apply head_insert_pair_le 1 hpairc b hbPair _
      · rw [show value v 1 ({s,r} : Finset Good) = v 1 s + v 1 r by
          simp only [value,Finset.sum_pair h.base.mate_last]]
        linarith [h.base.top1 r h.base.last_mem]
      · intro c hc
        have hcs : v 1 c ≤ v 1 s := by
          rcases Finset.mem_insert.mp hc with he | he
          · subst c
            exact le_rfl
          · have he := Finset.mem_singleton.mp he
            subst c
            exact h.base.top1 r h.base.last_mem
        linarith [h.spare_low,h.base.nonnegative 1 r]
    exact fun c hcC => (hCF c hcC).trans
      (value_subset_monotone h.base.nonnegative 1 (Finset.subset_insert _ _))
  have hbC : v 2 b ≤ value v 2 C := Finset.single_le_sum (fun c _ => h.base.nonnegative 2 c) (by simp [C])
  have heG : v 2 e ≤ value v 2 (commonBank e s) := by rw [h.bank_value]; linarith [h.base.nonnegative 2 s]
  have h2CN : Buys v 2 C N := pair_heads_le_of_atoms 2 x e hxe _ (hbx.trans hbC) ((heG.trans hG.le).trans hbC)
  have h2CW : Buys v 2 C W := buys_of_whole_le h.base.nonnegative 2 (hF.le.trans hbC)
  have hCp : C ⊆ pureGoods x y := Finset.insert_subset_iff.mpr ⟨h.base.pareto.1.1 h.spare_mem,
    Finset.insert_subset_iff.mpr ⟨h.base.pure h.base.mate_mem,Finset.singleton_subset_iff.mpr (h.base.pure h.base.last_mem)⟩⟩
  have hCF : Disjoint C F := by
    apply Finset.disjoint_left.mpr
    intro c hc hcF
    rcases Finset.mem_insert.mp hc with he | he
    · exact Finset.disjoint_left.mp h.base.pareto.2.2.1 h.spare_mem (he ▸ hcF)
    rcases Finset.mem_insert.mp he with he | he
    · exact h.base.not_right h.base.mate_mem (he ▸ hcF)
    · exact h.base.not_right h.base.last_mem ((Finset.mem_singleton.mp he) ▸ hcF)
  apply hno
  exact complete_three_buys h.base.nonnegative N W C y hstock h0NW h0NC
    (buys_pair_from_native_floor h.base.nonnegative 1 x (h.base.favorite 1) hNc.le hWfloor)
    h1WC h2CN h2CW
    (small_bundle_head_le_favorite v h.base.nonnegative 3 y (h.base.favorite 3) N hNc.le)
    (h.base.y_right hno h.base.top_mem 3 (Or.inr rfl))
    (h.base.y_pure_triple hno 3 (Or.inr rfl) hCp hCc (Or.inr hCF))

/-- A dominant foreign x forces the old raw E above the two crossed
mixed quotes. The actual unpaid native mixed head selects the padding. -/
theorem staffed_common_dominant_anchor
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b)
    (hbx : v 2 b ≤ v 2 x) (hG : value v 2 (commonBank e s) < v 2 x)
    (hF : value v 2 (insert t F) < v 2 x) : HasCompleteEFX v := by
  classical
  by_contra hno
  let W := insert t F
  let V := insert s F
  let M : Finset Good := {x,s,r}
  let N : Finset Good := {x,t,r}
  have hxs : x ≠ s := (mem_pureGoods.mp (h.base.pure h.base.mate_mem)).1.symm
  have hxt : x ≠ t := (mem_pureGoods.mp (h.base.pure h.base.top_mem)).1.symm
  have hxr : x ≠ r := (mem_pureGoods.mp (h.base.pure h.base.last_mem)).1.symm
  have hMv (i : Agent) : value v i M = v i x + v i s + v i r := by
    simp [M,value,hxs,hxr,h.base.mate_last]
    ring
  have hNv (i : Agent) : value v i N = v i x + v i t + v i r := by
    simp [N,value,hxt,hxr,h.base.top_last]
    ring
  have hMfloor (i : Agent) : v i x ≤ value v i M := by
    rw [hMv]
    linarith [h.base.nonnegative i s,h.base.nonnegative i r]
  have hNfloor (i : Agent) : v i x ≤ value v i N := by
    rw [hNv]
    linarith [h.base.nonnegative i t,h.base.nonnegative i r]
  have horder := h.order 2 (Or.inl rfl)
  have hGv := hG
  rw [h.bank_value] at hGv
  have hEbig : max (value v 2 (insert r F)) (value v 2 ({x,s} : Finset Good)) < value v 2 E := by
    by_contra! hcap
    apply h.base.failure_left hno 2 (Or.inl rfl)
    apply head_insert_pair_le 2 h.base.pareto.1.2.1 t (h.base.not_left h.base.top_mem) _ hcap
    intro c hcE
    have hbound := le_max_right (value v 2 (insert r F)) (value v 2 ({x,s} : Finset Good))
    have hpair : value v 2 ({x,s} : Finset Good) = v 2 x + v 2 s :=
      h.base.pair_value h.base.mate_mem 2
    rw [hpair] at hbound ⊢
    rw [h.left_eq] at hcE
    rcases Finset.mem_insert.mp hcE with he | he
    · subst c
      linarith [h.base.nonnegative 2 s]
    · have he := Finset.mem_singleton.mp he
      subst c
      linarith
  have hEF : value v 2 (insert r F) < value v 2 E := (le_max_left _ _).trans_lt hEbig
  have hEs : v 2 x + v 2 s < value v 2 E := by
    have hh := (le_max_right _ _).trans_lt hEbig
    simpa only [h.base.pair_value h.base.mate_mem] using hh
  have hEt : v 2 x + v 2 t < value v 2 E := by linarith
  have hEr : v 2 x + v 2 r < value v 2 E := by
    by_cases hrs : v 2 r ≤ v 2 s
    · linarith
    have hsr : v 2 s ≤ v 2 r := (lt_of_not_ge hrs).le
    have hEheads : HeadBound v 2 (insert t E) (value v 2 E) := by
      apply head_insert_pair_le 2 h.base.pareto.1.2.1 t (h.base.not_left h.base.top_mem) _ le_rfl
      intro c hcE
      rw [h.left_eq] at hcE
      rcases Finset.mem_insert.mp hcE with he | he
      · subst c
        linarith [h.base.nonnegative 2 s]
      · have he := Finset.mem_singleton.mp he
        subst c
        linarith
    have hFheads : HeadBound v 2 (insert s F) (value v 2 E) := by
      have hFv := value_insert v 2 r F (h.base.not_right h.base.last_mem)
      apply head_insert_pair_le 2 h.base.pareto.2.1.2.1 s (h.base.not_right h.base.mate_mem) _
      · linarith [h.base.nonnegative 2 r]
      · intro f hf
        have hfval : v 2 f ≤ value v 2 F := Finset.single_le_sum (fun c _ => h.base.nonnegative 2 c) hf
        linarith
    by_contra! hcap
    apply h.base.failure_both hno 2 (Or.inl rfl)
    constructor <;> intro c hc
    · have hh := (hEheads c hc).trans hcap
      simpa only [h.base.pair_value h.base.last_mem] using hh
    · have hh := (hFheads c hc).trans hcap
      simpa only [h.base.pair_value h.base.last_mem] using hh
  have hFatom (f : Good) (hf : f ∈ F) : v 2 f ≤ v 2 x := by
    have hsub : v 2 f ≤ value v 2 (insert t F) :=
      Finset.single_le_sum (fun c _ => h.base.nonnegative 2 c) (Finset.mem_insert_of_mem hf)
    exact hsub.trans hF.le
  have hC_W : HeadBound v 2 W (value v 2 E) := by
    have hxE : v 2 x ≤ value v 2 E := by linarith [h.base.nonnegative 2 s]
    exact buys_of_whole_le h.base.nonnegative 2 (hF.le.trans hxE)
  have hC_V : HeadBound v 2 V (value v 2 E) := by
    apply head_insert_pair_le 2 h.base.pareto.2.1.2.1 s (h.base.not_right h.base.mate_mem) _
    · have hsub := value_subset_monotone h.base.nonnegative 2 (Finset.subset_insert t F)
      linarith [h.base.nonnegative 2 s]
    · intro f hf
      linarith [hFatom f hf]
  have hC_M : HeadBound v 2 M (value v 2 E) := by
    have hpc : ({s,r} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,h.base.mate_last]
    apply head_insert_pair_le 2 hpc x (by simp [hxs,hxr]) _
    · rw [show value v 2 ({s,r} : Finset Good) = v 2 s + v 2 r by
        simp only [value,Finset.sum_pair h.base.mate_last]]
      linarith [h.base.nonnegative 2 e]
    · intro c hc
      rcases Finset.mem_insert.mp hc with he | he
      · subst c
        exact hEs.le
      · have he := Finset.mem_singleton.mp he
        subst c
        exact hEr.le
  have hC_N : HeadBound v 2 N (value v 2 E) := by
    have hpc : ({t,r} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,h.base.top_last]
    apply head_insert_pair_le 2 hpc x (by simp [hxt,hxr]) _
    · rw [show value v 2 ({t,r} : Finset Good) = v 2 t + v 2 r by
        simp only [value,Finset.sum_pair h.base.top_last]]
      linarith [h.base.nonnegative 2 e]
    · intro c hc
      rcases Finset.mem_insert.mp hc with he | he
      · subst c
        exact hEt.le
      · have he := Finset.mem_singleton.mp he
        subst c
        exact hEr.le
  have hD_M : HeadBound v 3 M (v 3 y) := by
    simpa only [h.outside_erase_top] using h.base.y_mixed hno h.base.top_mem 3 (Or.inr rfl)
  have hD_N : HeadBound v 3 N (v 3 y) := by
    simpa only [h.outside_erase_mate] using h.base.y_mixed hno h.base.mate_mem 3 (Or.inr rfl)
  have hstockM : Complete (![M,W,E,{y}] : Agent → Finset Good) := by
    simpa only [h.outside_erase_top] using h.base.raw_left_stock h.base.top_mem
  have hstockN : Complete (![N,V,E,{y}] : Agent → Finset Good) := by
    simpa only [h.outside_erase_mate] using h.base.raw_left_stock h.base.mate_mem
  have finish (U V' : Finset Good) (hstock : Complete (![U,V',E,{y}] : Agent → Finset Good))
      (hU0 : v 0 x ≤ value v 0 U) (hV1 : v 1 x ≤ value v 1 V')
      (h0UV : Buys v 0 U V') (h1VU : Buys v 1 V' U)
      (hCU : HeadBound v 2 U (value v 2 E)) (hCV : HeadBound v 2 V' (value v 2 E))
      (hDU : HeadBound v 3 U (v 3 y)) (hDV : HeadBound v 3 V' (v 3 y)) : False := by
    apply hno
    exact complete_three_buys h.base.nonnegative U V' E y hstock h0UV
      (buys_pair_from_native_floor h.base.nonnegative 0 x (h.base.favorite 0) h.base.pareto.1.2.1.le hU0)
      h1VU (buys_pair_from_native_floor h.base.nonnegative 1 x (h.base.favorite 1) h.base.pareto.1.2.1.le hV1)
      hCU hCV hDU hDV
      (small_bundle_head_le_favorite v h.base.nonnegative 3 y (h.base.favorite 3) E h.base.pareto.1.2.1.le)
  have h1MW : Buys v 1 M W := by
    have hh := native_pair_pad_heads 1 h.base.pareto.2.1.2.1 t (h.base.not_right h.base.top_mem)
      (fun f hf => h.base.right_rank h.base.top_mem hf)
    have hFM : value v 1 F ≤ value v 1 M := by rw [hMv]; linarith [h.base.low1,h.base.nonnegative 1 r]
    exact fun c hc => (hh c hc).trans hFM
  by_cases h0WM : Buys v 0 W M
  · have hxHead : x ∈ M.erase s := by simp [M,hxs]
    have hW0 : v 0 x ≤ value v 0 W :=
      (Finset.single_le_sum (fun c _ => h.base.nonnegative 0 c) hxHead).trans (h0WM s (by simp [M]))
    exact finish W M (complete_swap_first hstockM) hW0 (hMfloor 1) h0WM h1MW
      hC_W hC_M (h.base.y_right hno h.base.top_mem 3 (Or.inr rfl)) hD_M
  · have hFx : value v 0 F < v 0 x := by
      by_contra! hcap
      apply h0WM
      apply anchor_two_heads_of_margin 0 x (h.base.favorite 0)
        (by simp [Finset.card_insert_of_notMem,h.base.mate_last] : ({s,r} : Finset Good).card = 2)
        (by simp [hxs,hxr])
      intro c hc
      have hct : v 0 c ≤ v 0 t := by
        rcases Finset.mem_insert.mp hc with he | he
        · subst c
          exact h.base.top0 s h.base.mate_mem
        · have he := Finset.mem_singleton.mp he
          subst c
          exact h.base.top0 r h.base.last_mem
      change v 0 x + v 0 c ≤ value v 0 (insert t F)
      rw [value_insert v 0 t F (h.base.not_right h.base.top_mem)]
      linarith
    have h0NV : Buys v 0 N V := by
      apply head_insert_pair_le 0 h.base.pareto.2.1.2.1 s (h.base.not_right h.base.mate_mem) _
        (hFx.le.trans (hNfloor 0))
      intro f hf
      rw [hNv]
      linarith [show v 0 f ≤ v 0 x from h.base.favorite 0 f,h.base.top0 s h.base.mate_mem,h.base.nonnegative 0 r]
    have h1VN : Buys v 1 V N := by
      apply anchor_two_heads_of_margin 1 x (h.base.favorite 1)
        (by simp [Finset.card_insert_of_notMem,h.base.top_last] : ({t,r} : Finset Good).card = 2)
        (by simp [hxt,hxr])
      intro c hc
      have hcs : v 1 c ≤ v 1 s := by
        rcases Finset.mem_insert.mp hc with he | he
        · subst c
          exact h.base.top1 t h.base.top_mem
        · have he := Finset.mem_singleton.mp he
          subst c
          exact h.base.top1 r h.base.last_mem
      change v 1 x + v 1 c ≤ value v 1 (insert s F)
      rw [value_insert v 1 s F (h.base.not_right h.base.mate_mem)]
      linarith [show v 1 x ≤ value v 1 F from h.base.pareto.2.1.2.2]
    have hV1 : v 1 x ≤ value v 1 V := h.base.pareto.2.1.2.2.trans
      (value_subset_monotone h.base.nonnegative 1 (Finset.subset_insert _ _))
    exact finish N V hstockN (hNfloor 0) hV1 h0NV h1VN hC_N hC_V hD_N
      (h.base.y_right hno h.base.mate_mem 3 (Or.inr rfl))

theorem complete_staffed_common_dominant
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r e b : Good}
    (h : CommonCrossedContext v x y E F t s r e b)
    (hG : value v 2 (commonBank e s) < max (v 2 x) (v 2 b))
    (hF : value v 2 (insert t F) < max (v 2 x) (v 2 b)) : HasCompleteEFX v := by
  by_cases hbx : v 2 b ≤ v 2 x
  · rw [max_eq_left hbx] at hG hF
    exact staffed_common_dominant_anchor h hbx hG hF
  · have hxb : v 2 x ≤ v 2 b := (lt_of_not_ge hbx).le
    rw [max_eq_right hxb] at hG hF
    exact staffed_common_dominant_spare h hxb hG hF

end Pro22TwoClans

import Pro22TwoClans.StaffedSteepMixedDebt
import Pro22TwoClans.StaffedSteepExterior

/-!
The entire single-high-margin staffed route of the pinned manuscript.
Every exit uses physical packets and all literal deletion heads.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- All steep entrances close, including a physically exterior cheapest
atom, both-underfloor native offers, and the raw or mixed unpaid head. -/
theorem complete_staffed_steep
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w : Good}
    (h : SteepStaffedContext v x y E F t u w) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨r,hc⟩ := exists_steep_cut h hno
  by_cases hrO : r ∈ bankExterior x y E F
  · exact hno (staffed_steep_exterior_cut h hc hrO)
  have hrF : r ∈ F := by
    rcases Finset.mem_insert.mp hc.mem with he | he
    · exact False.elim (hrO (he.symm ▸ h.left_mem))
    rcases Finset.mem_insert.mp he with he | he
    · exact False.elim (hrO (he.symm ▸ h.right_mem))
    · exact he
  by_cases hfloor : v 1 x ≤ value v 1 (insert r E)
  · by_cases hguard : Buys v 1 (steepNativePair x t) (insert r E)
    · exact hno (staffed_steep_scalar_gates h hc hguard (hfloor.trans (le_max_left _ _)))
    by_cases hraw : value v 1 E ≤ value v 1 (steepNativePair x t)
    · obtain ⟨p,hpr,hF,hT,hPU,hPW⟩ := hc.core_pairs h hrF
      obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image E (v 1)
        (Finset.card_pos.mp (by rw [h.pareto.1.2.1]; decide))
      have hrem : (E.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,h.pareto.1.2.1]
      obtain ⟨b,hbEq⟩ := Finset.card_eq_one.mp hrem
      have hbR : b ∈ E.erase a := by rw [hbEq]; simp
      have hbE : b ∈ E := Finset.mem_of_mem_erase hbR
      have hab : a ≠ b := (Finset.mem_erase.mp hbR).1.symm
      have hE : E = {a,b} := by
        have he := Finset.insert_erase ha
        rw [hbEq] at he
        exact he.symm
      have har : a ≠ r := fun he => hc.not_left h (he ▸ ha)
      have hPval : value v 1 (mixedBank a r) = v 1 a + v 1 r := by simp [mixedBank,value,har]
      have hdebt : value v 1 (steepNativePair x t) < value v 1 (mixedBank a r) := by
        by_contra! hcap
        apply hguard
        apply head_insert_pair_le 1 h.pareto.1.2.1 r (hc.not_left h) _ hraw
        intro c hcE
        rw [hPval] at hcap
        linarith [hmax c hcE]
      have hmaximal : HeadBound v 1 (insert r E) (value v 1 (mixedBank a r)) := by
        apply head_insert_pair_le 1 h.pareto.1.2.1 r (hc.not_left h) _ (hraw.trans hdebt.le)
        intro c hcE
        rw [hPval]
        linarith [hmax c hcE]
      exact hno (complete_staffed_steep_mixed_debt
        ⟨h,hc,hab,hpr,hE,hF,hdebt,hmaximal⟩)
    · exact hno (staffed_steep_core_raw_debt h hc hrF (lt_of_not_ge hraw))
  · exact hno (staffed_steep_core_underfloor h hc hrF (lt_of_not_ge hfloor))

/-- A high native bank that weakly prefers its raw receipt. The two
nonsteep scalar gates are tested before the complete steep market. -/
theorem complete_staffed_high_own
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hhigh : ∀ a ∈ bankExterior x y E F, v 0 x + v 0 a ≤ value v 0 E)
    (hown : value v 0 F ≤ value v 0 E) : HasCompleteEFX v := by
  classical
  by_cases hhigh1 : ∀ a ∈ bankExterior x y E F, v 1 x + v 1 a ≤ value v 1 F
  · exact complete_both_high_staffed hn hxy hp h hhigh hhigh1
  have hlow : ∃ a ∈ bankExterior x y E F, value v 1 F < v 1 x + v 1 a := by
    push_neg at hhigh1
    exact hhigh1
  let O := bankExterior x y E F
  have hOc : O.card = 3 := staffed_exterior_card hxy h.1.1 h.2.1.1 h.1.2.1 h.2.1.2.1 h.2.2.1
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image O (v 1)
    (Finset.card_pos.mp (by rw [hOc]; decide))
  have hOt : (O.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
  obtain ⟨u,hu,hmaxu⟩ := Finset.exists_max_image (O.erase t) (v 1)
    (Finset.card_pos.mp (by rw [hOt]; decide))
  have hOtu : ((O.erase t).erase u).card = 1 := by rw [Finset.card_erase_of_mem hu,hOt]
  obtain ⟨w,hwEq⟩ := Finset.card_eq_one.mp hOtu
  have hwR : w ∈ (O.erase t).erase u := by rw [hwEq]; simp
  have hw : w ∈ O.erase t := Finset.mem_of_mem_erase hwR
  have huO : u ∈ O := Finset.mem_of_mem_erase hu
  have hwO : w ∈ O := Finset.mem_of_mem_erase hw
  have htu : t ≠ u := (Finset.mem_erase.mp hu).1.symm
  have htw : t ≠ w := (Finset.mem_erase.mp hw).1.symm
  have huw : u ≠ w := (Finset.mem_erase.mp hwR).1.symm
  have herase : O.erase t = ({u,w} : Finset Good) := by
    have hh := Finset.insert_erase hu
    rw [hwEq] at hh
    exact hh.symm
  have hOeq : O = ({t,u,w} : Finset Good) := by
    have hh := Finset.insert_erase ht
    rw [herase] at hh
    exact hh.symm
  have hwle : v 1 w ≤ v 1 u := hmaxu w hw
  have hlowt : value v 1 F < v 1 x + v 1 t := by
    obtain ⟨c,hc,hcval⟩ := hlow
    linarith [hmax c hc]
  by_cases hsmall : value v 1 F ≤ v 1 x + v 1 u + v 1 w
  · apply staffed_high_nonsteep_own hn hxy hp h hhigh hown t ht
    · rw [herase]
      simpa [value,huw,add_assoc] using hsmall
    · intro c hc
      have hcle := hmax c (Finset.mem_of_mem_erase hc)
      linarith [(show v 1 x ≤ value v 1 F from h.2.1.2.2)]
  by_cases hnonsteep : v 1 x + v 1 t ≤ value v 1 F + v 1 u
  · apply staffed_high_nonsteep_own hn hxy hp h hhigh hown u huO
    · have htR : t ∈ O.erase u := Finset.mem_erase.mpr ⟨htu,ht⟩
      have htval : v 1 t ≤ value v 1 (O.erase u) :=
        Finset.single_le_sum (fun c _ => hn 1 c) htR
      linarith
    · intro c hc
      linarith [hmax c (Finset.mem_of_mem_erase hc)]
  apply complete_staffed_steep
  refine ⟨hn,hxy,hp,h,hhigh,hown,ht,huO,hwO,htu,htw,huw,hOeq,hmax,
    lt_of_not_ge hsmall,?_⟩
  rw [max_eq_left hwle]
  exact lt_of_not_ge hnonsteep

/-- A high margin at the first staffed native row closes whether that
row prefers its own raw bank or its mate's. -/
theorem complete_staffed_high
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hhigh : ∀ a ∈ bankExterior x y E F, v 0 x + v 0 a ≤ value v 0 E) :
    HasCompleteEFX v := by
  by_cases hown : value v 0 F ≤ value v 0 E
  · exact complete_staffed_high_own hn hxy hp h hhigh hown
  by_cases hhigh1 : ∀ a ∈ bankExterior x y E F, v 1 x + v 1 a ≤ value v 1 F
  · exact complete_both_high_staffed hn hxy hp h hhigh hhigh1
  have hlow : ∃ a ∈ bankExterior x y E F, value v 1 F ≤ v 1 x + v 1 a := by
    push_neg at hhigh1
    obtain ⟨a,ha,hval⟩ := hhigh1
    exact ⟨a,ha,hval.le⟩
  exact staffed_preferred_mate_low_native hn hxy hp h (lt_of_not_ge hown) hlow

end Pro22TwoClans

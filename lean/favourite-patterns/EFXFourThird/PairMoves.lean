import EFXFourThird.PairSeed

/-!
  Physical inventory and literal debt lemmas for the pinned four-pair completion.
  This module does not yet prove the source/debtor case split.
-/

namespace EFXFourThird

open EFXThirdMethod.Foundation

theorem PairSeed.member_ne_free
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good} {g a : Good}
    {i : Agent} (hs : PairSeed v p P g) (ha : a ∈ P i) : a ≠ g := by
  intro he
  exact hs.free i (he ▸ ha)

theorem PairSeed.owner_unique
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good} {g a : Good}
    {i j : Agent} (hs : PairSeed v p P g) (hi : a ∈ P i) (hj : a ∈ P j) :
    i = j :=
  (hs.otherOwned a (hs.member_ne_free hi)).unique hi hj

/-- Replace one physical atom and give its former label the free role. -/
def swapFree (P : Agent → Finset Good) (i : Agent) (a g : Good) :
    Agent → Finset Good :=
  fun j => if j = i then insert g ((P i).erase a) else P j

theorem value_swapFree_same
    (v : Valuation) (p : Agent → Good) (P : Agent → Finset Good)
    (g : Good) (hs : PairSeed v p P g) (i : Agent) (a : Good) (ha : a ∈ P i) :
    value v i (swapFree P i a g i) = value v i (P i) - v i a + v i g := by
  have hgErase : g ∉ (P i).erase a := fun h => hs.free i (Finset.mem_of_mem_erase h)
  simp only [swapFree, ite_true]
  rw [value_insert v i g ((P i).erase a) hgErase]
  have h := value_erase v i a (P i) ha
  linarith

theorem PairSeed.swap_free
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g a : Good} {i : Agent}
    (hs : PairSeed v p P g) (ha : a ∈ P i) (hprice : v i a ≤ v i g) :
    PairSeed v p (swapFree P i a g) a := by
  have hag : a ≠ g := hs.member_ne_free ha
  have hgErase : g ∉ (P i).erase a := fun h => hs.free i (Finset.mem_of_mem_erase h)
  constructor
  · intro j
    by_cases hji : j = i
    · subst j
      simp only [swapFree, ite_true]
      rw [Finset.card_insert_of_notMem hgErase, Finset.card_erase_of_mem ha, hs.size i]
    · simpa [swapFree, hji] using hs.size j
  · intro j
    by_cases hji : j = i
    · subst j
      simp [swapFree, hag]
    · simpa [swapFree, hji] using
        (fun h : a ∈ P j => hji (hs.owner_unique h ha))
  · intro x hxa
    by_cases hxg : x = g
    · subst x
      refine ⟨i, by simp [swapFree], ?_⟩
      intro j hj
      by_contra hji
      exact hs.free j (by simpa [swapFree, hji] using hj)
    · have hm : ∀ j, x ∈ swapFree P i a g j ↔ x ∈ P j := by
        intro j
        by_cases hji : j = i
        · subst j
          simp [swapFree, hxg, hxa]
        · simp [swapFree, hji]
      obtain ⟨j, hj, huniq⟩ := hs.otherOwned x hxg
      exact ⟨j, (hm j).mpr hj, fun q hq => huniq q ((hm q).mp hq)⟩
  · intro j
    by_cases hji : j = i
    · subst j
      rw [value_swapFree_same v p P g hs i a ha]
      have hf := hs.native i
      linarith
    · simpa [swapFree, hji] using hs.native j

/-- At a priority maximum every old own atom buys the actual free atom. -/
theorem free_price_le_own_atom
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {r i : Agent} {g a : Good}
    (hm : PriorityMaximal v p r P g) (ha : a ∈ P i) :
    v i g ≤ v i a := by
  by_contra! h
  have hnew := hm.seed.swap_free ha h.le
  have hv := value_swapFree_same v p P g hm.seed i a ha
  apply no_strict_pareto hm hnew
  · intro j
    by_cases hji : j = i
    · subst j
      linarith
    · simp [swapFree, hji]
  · exact ⟨i, by linarith⟩

def StrictWholeEnvy (v : Valuation) (P : Agent → Finset Good) (i j : Agent) : Prop :=
  value v i (P i) < value v i (P j)

def SeedSource (v : Valuation) (P : Agent → Finset Good) (s : Agent) : Prop :=
  ∀ i, ¬ StrictWholeEnvy v P i s

/-- Strict true head debtor; its physical marked old atom is included. -/
def MarkDebt (v : Valuation) (P : Agent → Finset Good)
    (g : Good) (s i : Agent) (a : Good) : Prop :=
  i ≠ s ∧ a ∈ P s ∧ value v i (P i) < v i a + v i g

def appendFree (P : Agent → Finset Good) (s : Agent) (g : Good) :
    Agent → Finset Good :=
  fun j => if j = s then insert g (P s) else P j

/-- A source can be completed by appending the one actual unallocated good;
    this records the precise allocation rather than only its existence. -/
def CanAppend (v : Valuation) (P : Agent → Finset Good) (g : Good) : Prop :=
  ∃ s, Complete (appendFree P s g) ∧ LiteralEFX v (appendFree P s g)

theorem appendFree_complete
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g : Good} (hs : PairSeed v p P g) (s : Agent) :
    Complete (appendFree P s g) := by
  intro x
  by_cases hxg : x = g
  · subst x
    refine ⟨s, by simp [appendFree], ?_⟩
    intro j hj
    by_contra hjs
    exact hs.free j (by simpa [appendFree, hjs] using hj)
  · have hm : ∀ j, x ∈ appendFree P s g j ↔ x ∈ P j := by
      intro j
      by_cases hjs : j = s
      · subst j
        simp [appendFree, hxg]
      · simp [appendFree, hjs]
    obtain ⟨j, hj, hu⟩ := hs.otherOwned x hxg
    exact ⟨j, (hm j).mpr hj, fun q hq => hu q ((hm q).mp hq)⟩

/-- Each actual literal deletion from the appended source is paid or exhibits
    an old mark whose price together with the free good is unaffordable. -/
theorem source_append_or_mark_debt
    (v : Valuation) (hn : Nonnegative v) (p : Agent → Good)
    (hp : ∀ i, Favorite v i (p i))
    (P : Agent → Finset Good) (g : Good) (hs : PairSeed v p P g) (s : Agent)
    (hsource : SeedSource v P s) :
    (Complete (appendFree P s g) ∧ LiteralEFX v (appendFree P s g)) ∨
      ∃ i a, MarkDebt v P g s i a := by
  classical
  by_cases hd : ∃ i a, MarkDebt v P g s i a
  · exact Or.inr hd
  · apply Or.inl
    constructor
    · exact appendFree_complete hs s
    · have hmon : ∀ i, value v i (P i) ≤ value v i (appendFree P s g i) := by
        intro i
        by_cases his : i = s
        · subst i
          simp only [appendFree, ite_true]
          rw [value_insert v s g (P s) (hs.free s)]
          linarith [hn s g]
        · simp [appendFree, his]
      intro i j a ha
      by_cases hjs : j = s
      · subst j
        have ha' : a ∈ insert g (P s) := by simpa [appendFree] using ha
        by_cases his : i = s
        · subst i
          exact value_erase_le v hn s (appendFree P s g s) a ha
        · have hsourcePay : value v i (P s) ≤ value v i (P i) :=
            le_of_not_gt (hsource i)
          by_cases hag : a = g
          · subst a
            simpa [appendFree, Finset.erase_insert (hs.free s)] using
              (hsourcePay.trans (hmon i))
          · have haP : a ∈ P s := by
              exact (Finset.mem_insert.mp ha').resolve_left hag
            have hc : ((P s).erase a).card = 1 := by
              rw [Finset.card_erase_of_mem haP, hs.size s]
            obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
            have hbe : b ∈ (P s).erase a := by rw [hb]; exact Finset.mem_singleton_self b
            have hbP : b ∈ P s := Finset.mem_of_mem_erase hbe
            have hgb : g ≠ b := (hs.member_ne_free hbP).symm
            have hpay : v i b + v i g ≤ value v i (P i) := by
              by_contra! hlt
              exact hd ⟨i, b, his, hbP, hlt⟩
            have he : (insert g (P s)).erase a = ({g,b} : Finset Good) := by
              rw [Finset.erase_insert_of_ne (Ne.symm hag), hb]
            have he' : (appendFree P s g s).erase a = ({g,b} : Finset Good) := by
              simpa [appendFree] using he
            rw [he']
            have hf : value v i ({g,b} : Finset Good) = v i b + v i g := by
              simp [value, hgb, add_comm]
            rw [hf]
            exact hpay.trans (hmon i)
      · have hm : appendFree P s g j = P j := by simp [appendFree, hjs]
        rw [hm] at ha ⊢
        exact (small_bundle_head_le_favorite v hn i (p i) (hp i)
          (P j) (by rw [hs.size j]) a ha).trans ((hs.native i).trans (hmon i))

end EFXFourThird

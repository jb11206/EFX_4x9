import Pro211HigherCap.OnePadScalar

/-! Invariant physical guards for the upper C gap. UNCHECKED SOURCE. -/
namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

def NativeZThreeCap (v : Valuation) (i : Agent) : Prop :=
  ∀ T : Finset Good, T ⊆ ({2,5,6,7,8} : Finset Good) →
    T.card = 3 → value v i T ≤ v i 0

/-- The spare inequality is invariant under a renaming of the four
outside physical labels. It asserts no strict singleton ordering. -/
def NativeCSpare (v : Valuation) : Prop :=
  ∀ a b k t : Good,
    5 ≤ a.val → 5 ≤ b.val → 5 ≤ k.val → 5 ≤ t.val →
    a ≠ b → a ≠ k → a ≠ t → b ≠ k → b ≠ t → k ≠ t →
    v 2 a + v 2 b - (v 2 1 - v 2 2) ≤ max (v 2 k) (v 2 t)

theorem native_CSpare_of_rank_upper {v : Valuation}
    (rank : COutsideRank v)
    (upper : v 2 5 + v 2 6 - v 2 7 < v 2 1 - v 2 2) :
    NativeCSpare v := by
  rcases rank with ⟨r56,r67,r78⟩
  have label : ∀ a : Good, 5 ≤ a.val → a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by decide
  have top (a b : Good) (ha : 5≤a.val) (hb : 5≤b.val) (hab : a≠b) :
      v 2 a+v 2 b≤v 2 5+v 2 6 := by
    rcases label a ha with rfl|rfl|rfl|rfl <;>
      rcases label b hb with rfl|rfl|rfl|rfl
    all_goals first | exact (hab rfl).elim | linarith
  have one (k t : Good) (hk : 5≤k.val) (ht : 5≤t.val) (hkt : k≠t) :
      v 2 7≤max (v 2 k) (v 2 t) := by
    rcases label k hk with rfl|rfl|rfl|e
    · have a := le_max_left (v 2 5) (v 2 t); linarith
    · have a := le_max_left (v 2 6) (v 2 t); linarith
    · exact le_max_left _ _
    have n : t≠8 := fun et => hkt (e.trans et.symm)
    rcases label t ht with rfl|rfl|rfl|et
    · have a := le_max_right (v 2 k) (v 2 5); linarith
    · have a := le_max_right (v 2 k) (v 2 6); linarith
    · exact le_max_right _ _
    · exact (n et).elim
  intro a b k t ha hb hk ht hab _ _ _ _ hkt
  linarith [top a b ha hb hab,one k t hk ht hkt]

theorem NativeCSpare.permute {v : Valuation} (spare : NativeCSpare v)
    (e : Equiv.Perm Good)
    (fixed : ∀ t : Good, t.val < 5 → e t = t) :
    NativeCSpare (fun i t => v i (e t)) := by
  intro a b k t ha hb hk ht hab hak hat hbk hbt hkt
  have e1 := fixed 1 (by decide)
  have e2 := fixed 2 (by decide)
  have fact := spare (e a) (e b) (e k) (e t)
    (native_index_ge e fixed (by decide) a ha)
    (native_index_ge e fixed (by decide) b hb)
    (native_index_ge e fixed (by decide) k hk)
    (native_index_ge e fixed (by decide) t ht)
    (fun he => hab (e.injective he))
    (fun he => hak (e.injective he))
    (fun he => hat (e.injective he))
    (fun he => hbk (e.injective he))
    (fun he => hbt (e.injective he))
    (fun he => hkt (e.injective he))
  simpa only [e1,e2] using fact

theorem NativeOnePad.permute {v : Valuation} (one : NativeOnePad v)
    (e : Equiv.Perm Good)
    (fixed : ∀ t : Good, t.val < 5 → e t = t) :
    NativeOnePad (fun i t => v i (e t)) := by
  intro t ht
  have e2 := fixed 2 (by decide)
  have e3 := fixed 3 (by decide)
  have e4 := fixed 4 (by decide)
  simpa only [e2,e3,e4] using one (e t)
    (native_index_ge e fixed (by decide) t ht)

theorem native_value_image (v : Valuation) (i : Agent)
    (e : Equiv.Perm Good) (T : Finset Good) :
    value v i (T.image e) = value (fun j g => v j (e g)) i T := by
  classical
  unfold value
  rw [Finset.sum_image]
  intro a ha b hb eq
  exact e.injective eq

theorem NativeZThreeCap.permute {v : Valuation} {i : Agent}
    (cap : NativeZThreeCap v i) (e : Equiv.Perm Good)
    (fixed : ∀ t : Good, t.val < 5 → e t = t) :
    NativeZThreeCap (fun j t => v j (e t)) i := by
  classical
  intro T sub card
  have e0 := fixed 0 (by decide)
  have e2 := fixed 2 (by decide)
  have imageSub : T.image e ⊆ ({2,5,6,7,8} : Finset Good) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    have hb' := sub hb
    have physical : ∀ c : Good, c∈({2,5,6,7,8}:Finset Good) →
        c=2 ∨ 5≤c.val := by decide
    have cases : b = 2 ∨ 5 ≤ b.val := physical b hb'
    rcases cases with rfl | houtside
    · simp [e2]
    · have lower := native_index_ge e fixed (by decide : 5 ≤ 5) b houtside
      have mem : ∀ c : Good, 5 ≤ c.val → c ∈ ({2,5,6,7,8} : Finset Good) := by decide
      exact mem (e b) lower
  have imageCard : (T.image e).card = 3 := by
    rw [Finset.card_image_of_injective _ e.injective,card]
  have fact := cap (T.image e) imageSub imageCard
  rw [native_value_image] at fact
  simpa only [e0] using fact

theorem native_Z3_cases (T : Finset Good)
    (sub : T ⊆ ({2,5,6,7,8} : Finset Good)) (card : T.card = 3) :
    T = ({2,5,6} : Finset Good) ∨
    T = ({2,5,7} : Finset Good) ∨
    T = ({2,5,8} : Finset Good) ∨
    T = ({2,6,7} : Finset Good) ∨
    T = ({2,6,8} : Finset Good) ∨
    T = ({2,7,8} : Finset Good) ∨
    T = ({5,6,7} : Finset Good) ∨
    T = ({5,6,8} : Finset Good) ∨
    T = ({5,7,8} : Finset Good) ∨
    T = ({6,7,8} : Finset Good) := by
  have mem : T ∈ ({2,5,6,7,8} : Finset Good).powersetCard 3 := Finset.mem_powersetCard.mpr ⟨sub,card⟩
  have list : ({2,5,6,7,8} : Finset Good).powersetCard 3 = ({{2,5,6},{2,5,7},{2,5,8},{2,6,7},{2,6,8},{2,7,8},{5,6,7},{5,6,8},{5,7,8},{6,7,8}} : Finset (Finset Good)) := by decide
  rw [list] at mem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using mem

macro "native_zthree_facts " cap:term : tactic =>
  `(tactic| (
    have := ($cap) ({2,5,6} : Finset Good) (by decide) (by decide)
    have := ($cap) ({2,5,7} : Finset Good) (by decide) (by decide)
    have := ($cap) ({2,5,8} : Finset Good) (by decide) (by decide)
    have := ($cap) ({2,6,7} : Finset Good) (by decide) (by decide)
    have := ($cap) ({2,6,8} : Finset Good) (by decide) (by decide)
    have := ($cap) ({2,7,8} : Finset Good) (by decide) (by decide)
    have := ($cap) ({5,6,7} : Finset Good) (by decide) (by decide)
    have := ($cap) ({5,6,8} : Finset Good) (by decide) (by decide)
    have := ($cap) ({5,7,8} : Finset Good) (by decide) (by decide)
    have := ($cap) ({6,7,8} : Finset Good) (by decide) (by decide)
  ))


def NativeDThreeBudget (v : Valuation) : Prop :=
  ∀ T : Finset Good, T ⊆ ({5,6,7,8} : Finset Good) →
    T.card = 3 → value v 3 T ≤ v 3 3 + v 3 4 - v 3 2

theorem native_S3_cases (T : Finset Good)
    (sub : T ⊆ ({5,6,7,8} : Finset Good)) (card : T.card = 3) :
    T = ({5,6,7} : Finset Good) ∨
    T = ({5,6,8} : Finset Good) ∨
    T = ({5,7,8} : Finset Good) ∨
    T = ({6,7,8} : Finset Good) := by
  have mem : T ∈ ({5,6,7,8} : Finset Good).powersetCard 3 := Finset.mem_powersetCard.mpr ⟨sub,card⟩
  have list : ({5,6,7,8} : Finset Good).powersetCard 3 = ({{5,6,7},{5,6,8},{5,7,8},{6,7,8}} : Finset (Finset Good)) := by decide
  rw [list] at mem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using mem

theorem NativeDThreeBudget.permute {v : Valuation}
    (cap : NativeDThreeBudget v) (e : Equiv.Perm Good)
    (fixed : ∀ t : Good, t.val < 5 → e t = t) :
    NativeDThreeBudget (fun j t => v j (e t)) := by
  classical
  intro T sub card
  have e2 := fixed 2 (by decide)
  have e3 := fixed 3 (by decide)
  have e4 := fixed 4 (by decide)
  have imageSub : T.image e ⊆ ({5,6,7,8} : Finset Good) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    have hb' := sub hb
    have physical : ∀ c : Good, c∈({5,6,7,8}:Finset Good) →
        5≤c.val := by decide
    have outside : 5 ≤ b.val := physical b hb'
    have lower := native_index_ge e fixed (by decide : 5 ≤ 5) b outside
    have mem : ∀ c : Good, 5 ≤ c.val → c ∈ ({5,6,7,8} : Finset Good) := by decide
    exact mem (e b) lower
  have imageCard : (T.image e).card = 3 := by
    rw [Finset.card_image_of_injective _ e.injective,card]
  have fact := cap (T.image e) imageSub imageCard
  rw [native_value_image] at fact
  simpa only [e2,e3,e4] using fact

theorem native_fixed_symm (e : Equiv.Perm Good)
    (fixed : ∀ t : Good, t.val < 5 → e t = t) :
    ∀ t : Good, t.val < 5 → e.symm t = t := by
  intro t ht
  apply e.injective
  rw [Equiv.apply_symm_apply,fixed t ht]

end Pro211HigherCap


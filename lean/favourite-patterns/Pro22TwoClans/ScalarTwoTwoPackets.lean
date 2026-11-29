import Pro22TwoClans.ScalarThin
import Pro22TwoClans.ScalarTurnover
import Pro22TwoClans.ScalarReindex
import Pro22TwoClans.ScalarNativeGeometry

/-!
# Physical packet arithmetic for the two-plus-two scalar recuts

Only low-index sets describe a layout.  The actual goods remain the
original Fin 9 labels.  The head lemma includes deletion of the core,
and deletion of every low, regardless of its price.

                                                          
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace ScalarTwoTwo

def packet (base : Agent → Good) (low : Fin 5 → Good)
    (b : Agent) (K : Finset (Fin 5)) : Finset Good :=
  insert (base b) (K.image low)

def price (w : Valuation) (base : Agent → Good) (low : Fin 5 → Good)
    (i b : Agent) (K : Finset (Fin 5)) : ℝ :=
  w i (base b) + ∑ k ∈ K, w i (low k)

theorem packet_value
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (w : Valuation)
    (i b : Agent) (K : Finset (Fin 5)) :
    value w i (packet base low b K) = price w base low i b K := by
  have hnot : base b ∉ K.image low := by
    intro hm
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
    exact h.base_ne_low b k hk.symm
  unfold packet price value
  rw [Finset.sum_insert hnot,Finset.sum_image]
  intro a _ c _ he
  exact h.lowInjective he

theorem packet_one_core
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (b : Agent) (K : Finset (Fin 5)) :
    ∃! c, c ∈ B ∧ c ∈ packet base low b K := by
  refine ⟨base b,⟨h.core b,by simp [packet]⟩,?_⟩
  intro c hc
  rcases Finset.mem_insert.mp hc.2 with he | hm
  · exact he
  · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
    exact False.elim (h.low k (hk.symm ▸ hc.1))

theorem packet_card
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (b : Agent) (K : Finset (Fin 5)) :
    (packet base low b K).card = K.card + 1 := by
  have hnot : base b ∉ K.image low := by
    intro hm
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
    exact h.base_ne_low b k hk.symm
  rw [packet,Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ h.lowInjective]

/-- Every physical head is bought if every actual low-deletion bill is
bought.  When the core itself is deleted, one low replaces it and the
universal premium comparison pays that remaining physical head. -/
theorem packet_head_bound
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (w : Valuation)
    (hpremium : ∀ i c, c ∈ B → ∀ l, l ∉ B → w i l ≤ w i c)
    (i b : Agent) (K : Finset (Fin 5)) (u : ℝ) (hu : 0 ≤ u)
    (hpaid : ∀ k ∈ K, price w base low i b (K.erase k) ≤ u) :
    HeadBound w i (packet base low b K) u := by
  classical
  intro g hg
  have hval := packet_value h w i b K
  have herase := value_erase w i g (packet base low b K) hg
  rcases Finset.mem_insert.mp hg with he | hm
  · subst g
    by_cases hK : K.Nonempty
    · obtain ⟨k,hk⟩ := hK
      have hp := hpaid k hk
      have hs := Finset.sum_erase_add K (fun k => w i (low k)) hk
      have hc := hpremium i (base b) (h.core b) (low k) (h.low k)
      unfold price at hval hp
      linarith
    · have hnil : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hK
      simpa [packet,hnil,value] using hu
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
    have hp := hpaid k hk
    have hs := Finset.sum_erase_add K (fun k => w i (low k)) hk
    unfold price at hval hp
    linarith

theorem packet_head_iff
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (w : Valuation)
    (hpremium : ∀ i c, c ∈ B → ∀ l, l ∉ B → w i l ≤ w i c)
    (i b : Agent) (K : Finset (Fin 5)) (u : ℝ) (hu : 0 ≤ u) :
    HeadBound w i (packet base low b K) u ↔
      ∀ k ∈ K, price w base low i b (K.erase k) ≤ u := by
  constructor
  · intro hh k hk
    have hmem : low k ∈ packet base low b K := by
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
    have he := value_erase w i (low k) (packet base low b K) hmem
    have hp := hh (low k) hmem
    have hv := packet_value h w i b K
    have hs := Finset.sum_erase_add K (fun k => w i (low k)) hk
    unfold price at hv ⊢
    linarith
  · exact packet_head_bound h w hpremium i b K u hu

/-- A complete literal EFX check reduces to finitely many low-deletion
inequalities; the universally dominant core pays the omitted-core head. -/
theorem layout_efx
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (w : Valuation) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ l, l ∉ B → w i l ≤ w i c)
    (e : Agent → Agent) (K : Agent → Finset (Fin 5))
    (hpaid : ∀ i j, i ≠ j → ∀ k ∈ K j,
      price w base low i (e j) ((K j).erase k) ≤ price w base low i (e i) (K i)) :
    LiteralEFX w (scalarLayoutBy base low e K) := by
  intro i j g hg
  by_cases hij : i = j
  · subst j
    exact value_erase_le w hn i _ g hg
  · apply packet_head_bound h w hpremium i (e j) (K j)
      (value w i (scalarLayoutBy base low e K i))
      (value_nonnegative w hn i _) _ g hg
    intro k hk
    rw [show scalarLayoutBy base low e K i = packet base low (e i) (K i) from rfl,
      packet_value h]
    exact hpaid i j hij k hk

theorem layout_old_paid
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (w : Valuation) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ l, l ∉ B → w i l ≤ w i c)
    (X : Agent → Finset Good) (b : Agent) (K : Finset (Fin 5))
    (hpaid : ∀ i k, k ∈ K → price w base low i b (K.erase k) ≤ value w i (X i)) :
    OldPaidHeads w X (packet base low b K) := by
  intro i
  exact packet_head_bound h w hpremium i b K _ (value_nonnegative w hn i _) (hpaid i)

theorem packet_one_head
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (w : Valuation) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ l, l ∉ B → w i l ≤ w i c)
    (i b : Agent) (k : Fin 5) (u : ℝ) (hb : w i (base b) ≤ u) :
    HeadBound w i (packet base low b {k}) u := by
  apply packet_head_bound h w hpremium i b {k} u ((hn i (base b)).trans hb)
  intro t ht
  have he : t = k := by simpa using ht
  subst t
  simpa [price] using hb

theorem packet_two_heads
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (w : Valuation) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ l, l ∉ B → w i l ≤ w i c)
    (i b : Agent) (k l : Fin 5) (hkl : k ≠ l) (u : ℝ)
    (hk : w i (base b) + w i (low k) ≤ u)
    (hl : w i (base b) + w i (low l) ≤ u) :
    HeadBound w i (packet base low b {k,l}) u := by
  have hu : 0 ≤ u := by linarith [hn i (base b),hn i (low k)]
  apply packet_head_bound h w hpremium i b {k,l} u hu
  intro t ht
  have he : t = k ∨ t = l := by simpa using ht
  rcases he with rfl | rfl
  · simpa [price,hkl,hkl.symm] using hl
  · simpa [price,hkl,hkl.symm] using hk

end ScalarTwoTwo

end Pro22TwoClans

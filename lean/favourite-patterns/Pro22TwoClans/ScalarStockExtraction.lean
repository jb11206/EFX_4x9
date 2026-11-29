import Pro22TwoClans.ScalarLayouts

/-!
# Recovering the physical stock from a scalar state

The core at each row is the unique retained physical core.  The low
labels below merely name the physical tail members; they never replace
the physical order used in price ties.  Exhaustion of all nine goods
proves that the five displayed low names are pairwise distinct.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem scalar_vec_four_eta (b : Agent → Good) :
    (![b 0,b 1,b 2,b 3] : Agent → Good) = b := by
  funext i
  fin_cases i <;> rfl

theorem scalar_vec_five_eta (l : Fin 5 → Good) :
    (![l 0,l 1,l 2,l 3,l 4] : Fin 5 → Good) = l := by
  funext i
  fin_cases i <;> rfl

theorem image_fin_five (f : Fin 5 → Good) :
    (Finset.univ : Finset (Fin 5)).image f = {f 0,f 1,f 2,f 3,f 4} := by
  ext g
  constructor
  · intro hg
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hg
    fin_cases k <;> simp
  · intro hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem PartialCoreState.exists_core_labels
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X) :
    ∃ base : Agent → Good, ∀ i, base i ∈ B ∧ base i ∈ X i := by
  classical
  choose base hb using fun i => (hX.cores i).exists
  exact ⟨base,hb⟩

theorem PartialCoreState.tail_outside
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    (base : Agent → Good) (hb : ∀ i, base i ∈ B ∧ base i ∈ X i)
    (i : Agent) (g : Good) (hg : g ∈ (X i).erase (base i)) : g ∉ B := by
  intro hgB
  have he : g = base i := (hX.cores i).unique
    ⟨hgB,Finset.mem_of_mem_erase hg⟩ (hb i)
  exact (Finset.mem_erase.mp hg).1 he

theorem core_packet_one
    (T : Finset Good) (c : Good) (hc : c ∈ T) (hcard : T.card = 1) : T = {c} := by
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hcard
  have he : c = d := by simpa [hd] using hc
  simpa [he] using hd

theorem core_packet_two
    (T : Finset Good) (c : Good) (hc : c ∈ T) (hcard : T.card = 2) :
    ∃ x, x ∈ T.erase c ∧ T = {c,x} := by
  have ht : (T.erase c).card = 1 := by rw [Finset.card_erase_of_mem hc,hcard]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp ht
  refine ⟨x,by simp [hx],?_⟩
  calc
    T = insert c (T.erase c) := (Finset.insert_erase hc).symm
    _ = {c,x} := by rw [hx]

theorem core_packet_three
    (T : Finset Good) (c : Good) (hc : c ∈ T) (hcard : T.card = 3) :
    ∃ x y, x ∈ T.erase c ∧ y ∈ T.erase c ∧ T = {c,x,y} := by
  have ht : (T.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc,hcard]
  obtain ⟨x,y,_,hxy⟩ := Finset.card_eq_two.mp ht
  refine ⟨x,y,by simp [hxy],by simp [hxy],?_⟩
  calc
    T = insert c (T.erase c) := (Finset.insert_erase hc).symm
    _ = {c,x,y} := by rw [hxy]

theorem core_packet_four
    (T : Finset Good) (c : Good) (hc : c ∈ T) (hcard : T.card = 4) :
    ∃ x y t, x ∈ T.erase c ∧ y ∈ T.erase c ∧ t ∈ T.erase c ∧ T = {c,x,y,t} := by
  have ht : (T.erase c).card = 3 := by rw [Finset.card_erase_of_mem hc,hcard]
  obtain ⟨x,y,t,_,_,_,hxyz⟩ := Finset.card_eq_three.mp ht
  refine ⟨x,y,t,by simp [hxyz],by simp [hxyz],by simp [hxyz],?_⟩
  calc
    T = insert c (T.erase c) := (Finset.insert_erase hc).symm
    _ = {c,x,y,t} := by rw [hxyz]

/-- All five low names are distinct because they cover the five actual
noncores, after appending the genuinely free fifth name. -/
theorem scalar_inventory_from_coverage
    {B : Finset Good} {X : Agent → Finset Good}
    (hX : PartialCoreState B X) (hload : physicalLoad X = 8)
    (base : Agent → Good) (hb : ∀ i, base i ∈ B ∧ base i ∈ X i)
    (low : Fin 5 → Good) (hlow : ∀ k, low k ∉ B)
    (hq : ∀ i, low 4 ∉ X i)
    (hcover : ∀ i, X i ⊆ insert (base i) ((Finset.univ : Finset (Fin 5)).image low)) :
    ScalarInventory B base low := by
  classical
  let L := (Finset.univ : Finset (Fin 5)).image low
  have hstate := hX.append 0 (low 4) hq
  have hsize := physicalLoad_append X 0 (low 4) (hq 0)
  have hcomplete := hstate.complete (by omega)
  have hL : L = (Finset.univ : Finset Good) \ B := by
    ext g
    constructor
    · intro hg
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hlow k⟩
    · intro hg
      have hgB := (Finset.mem_sdiff.mp hg).2
      obtain ⟨i,hi,_⟩ := hcomplete g
      have hg4 : g = low 4 ∨ g ∈ X i := by
        by_cases hi0 : i = 0
        · subst i
          simpa [appendFree] using hi
        · exact Or.inr (by simpa [appendFree,hi0] using hi)
      rcases hg4 with rfl | hgX
      · exact Finset.mem_image.mpr ⟨4,Finset.mem_univ _,rfl⟩
      · rcases Finset.mem_insert.mp (hcover i hgX) with he | he
        · exact False.elim (hgB (he.symm ▸ (hb i).1))
        · exact he
  have hcard : L.card = 5 := by
    rw [hL,Finset.card_sdiff_of_subset (Finset.subset_univ _),hX.core_card]
    norm_num
  have hinjOn : Set.InjOn low (Finset.univ : Finset (Fin 5)) :=
    Finset.card_image_iff.mp (by simpa [L] using hcard)
  refine ⟨fun i => (hb i).1,hX.cores_injective base (fun i => (hb i).2),
    hX.cores_cover base (fun i => (hb i).1) (fun i => (hb i).2),hlow,?_⟩
  intro i j he
  exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) he

theorem ScalarInventory.bases_eq
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) : B = {base 0,base 1,base 2,base 3} := by
  ext g
  constructor
  · intro hg
    obtain ⟨i,hi⟩ := h.coreCover g hg
    fin_cases i <;> simp [← hi]
  · intro hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact h.core _

theorem ScalarInventory.low_image
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) :
    (Finset.univ : Finset (Fin 5)).image low = (Finset.univ : Finset Good) \ B := by
  have hsub : (Finset.univ : Finset (Fin 5)).image low ⊆ (Finset.univ : Finset Good) \ B := by
    intro g hg
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h.low k⟩
  have hB : B = (Finset.univ : Finset Agent).image base := by
    ext g
    constructor
    · intro hg
      obtain ⟨i,hi⟩ := h.coreCover g hg
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    · intro hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact h.core i
  have hcB : B.card = 4 := by rw [hB,Finset.card_image_of_injective _ h.coreInjective]; simp
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),hcB,
    Finset.card_image_of_injective _ h.lowInjective]
  norm_num

theorem ScalarInventory.lows_eq
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) :
    (Finset.univ : Finset Good) \ B = {low 0,low 1,low 2,low 3,low 4} := by
  rw [← h.low_image,image_fin_five]

/-- Physical names for the 3+2+2+1 packet-cardinality pattern.  Whether
the doubled row is a source is decided separately by the actual graph. -/
theorem extract_double_single_single
    {B : Finset Good} {X : Agent → Finset Good}
    (hX : PartialCoreState B X) (hload : physicalLoad X = 8)
    (h0 : (X 0).card = 3) (h1 : (X 1).card = 2)
    (h2 : (X 2).card = 2) (h3 : (X 3).card = 1) :
    ∃ base : Agent → Good, ∃ low : Fin 5 → Good,
      ScalarInventory B base low ∧
      X = ![{base 0,low 0,low 1},{base 1,low 2},{base 2,low 3},{base 3}] ∧
      ∀ i, low 4 ∉ X i := by
  classical
  obtain ⟨base,hb⟩ := hX.exists_core_labels
  obtain ⟨x,y,hx,hy,hX0⟩ := core_packet_three (X 0) (base 0) (hb 0).2 h0
  obtain ⟨t,ht,hX1⟩ := core_packet_two (X 1) (base 1) (hb 1).2 h1
  obtain ⟨p,hp,hX2⟩ := core_packet_two (X 2) (base 2) (hb 2).2 h2
  have hX3 := core_packet_one (X 3) (base 3) (hb 3).2 h3
  obtain ⟨q,hq⟩ := hX.exists_free (by omega)
  let low : Fin 5 → Good := ![x,y,t,p,q]
  have hlow : ∀ k, low k ∉ B := by
    intro k
    fin_cases k
    · exact hX.tail_outside base hb 0 x hx
    · exact hX.tail_outside base hb 0 y hy
    · exact hX.tail_outside base hb 1 t ht
    · exact hX.tail_outside base hb 2 p hp
    · exact hX.free_not_core hq
  have hcover : ∀ i, X i ⊆ insert (base i) ((Finset.univ : Finset (Fin 5)).image low) := by
    intro i g hg
    have mem (k : Fin 5) : low k ∈ (Finset.univ : Finset (Fin 5)).image low :=
      Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
    have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hic with rfl | rfl | rfl | rfl
    · simp only [hX0,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem 0)
      · exact Finset.mem_insert_of_mem (mem 1)
    · simp only [hX1,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem 2)
    · simp only [hX2,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem 3)
    · have he : g = base 3 := by simpa [hX3] using hg
      subst g
      exact Finset.mem_insert_self _ _
  refine ⟨base,low,scalar_inventory_from_coverage hX hload base hb low hlow hq hcover,?_,hq⟩
  funext i
  fin_cases i <;> simp [low,hX0,hX1,hX2,hX3]

/-- The same physical stock when the doubled packet belongs to the
third row and the first two rows each carry one low. -/
theorem extract_single_single_double
    {B : Finset Good} {X : Agent → Finset Good}
    (hX : PartialCoreState B X) (hload : physicalLoad X = 8)
    (h0 : (X 0).card = 2) (h1 : (X 1).card = 2)
    (h2 : (X 2).card = 3) (h3 : (X 3).card = 1) :
    ∃ base : Agent → Good, ∃ low : Fin 5 → Good,
      ScalarInventory B base low ∧
      X = ![{base 0,low 0},{base 1,low 1},{base 2,low 2,low 3},{base 3}] ∧
      ∀ i, low 4 ∉ X i := by
  let e : Equiv.Perm Agent := Equiv.swap 0 2
  have he1 : Equiv.swap (0 : Agent) 2 1 = 1 := by decide
  have he3 : Equiv.swap (0 : Agent) 2 3 = 3 := by decide
  let X' : Agent → Finset Good := fun i => X (e i)
  have hload' : physicalLoad X' = 8 := by rw [physicalLoad_permute]; exact hload
  obtain ⟨b,l,hinv,hshape,hq⟩ := extract_double_single_single (hX.permute e) hload'
    (by simpa [e,X',he1,he3] using h2) (by simpa [e,X',he1,he3] using h1)
    (by simpa [e,X',he1,he3] using h0) (by simpa [e,X',he1,he3] using h3)
  let f : Equiv.Perm (Fin 5) := Equiv.ofBijective (![3,2,0,1,4] : Fin 5 → Fin 5) (by decide)
  let base : Agent → Good := fun i => b (e i)
  let low : Fin 5 → Good := fun k => l (f k)
  refine ⟨base,low,(hinv.permute_cores e).permute_lows f,?_,?_⟩
  · funext i
    have hh := congrFun hshape (e i)
    fin_cases i <;> simpa [X',e,base,low,f,he1,he3] using hh
  · intro i
    have hh := hq (e i)
    fin_cases i <;> simpa [X',e,low,f,he1,he3] using hh

theorem extract_three_single
    {B : Finset Good} {X : Agent → Finset Good}
    (hX : PartialCoreState B X) (hload : physicalLoad X = 8)
    (h0 : (X 0).card = 4) (h1 : (X 1).card = 2)
    (h2 : (X 2).card = 1) (h3 : (X 3).card = 1) :
    ∃ base : Agent → Good, ∃ low : Fin 5 → Good,
      ScalarInventory B base low ∧
      X = ![{base 0,low 0,low 1,low 2},{base 1,low 3},{base 2},{base 3}] ∧
      ∀ i, low 4 ∉ X i := by
  classical
  obtain ⟨base,hb⟩ := hX.exists_core_labels
  obtain ⟨a,b,c,ha,hb',hc,hX0⟩ := core_packet_four (X 0) (base 0) (hb 0).2 h0
  obtain ⟨d,hd,hX1⟩ := core_packet_two (X 1) (base 1) (hb 1).2 h1
  have hX2 := core_packet_one (X 2) (base 2) (hb 2).2 h2
  have hX3 := core_packet_one (X 3) (base 3) (hb 3).2 h3
  obtain ⟨q,hq⟩ := hX.exists_free (by omega)
  let low : Fin 5 → Good := ![a,b,c,d,q]
  have hlow : ∀ k, low k ∉ B := by
    intro k
    fin_cases k
    · exact hX.tail_outside base hb 0 a ha
    · exact hX.tail_outside base hb 0 b hb'
    · exact hX.tail_outside base hb 0 c hc
    · exact hX.tail_outside base hb 1 d hd
    · exact hX.free_not_core hq
  have hcover : ∀ i, X i ⊆ insert (base i) ((Finset.univ : Finset (Fin 5)).image low) := by
    intro i g hg
    fin_cases i <;> simp [hX0,hX1,hX2,hX3,image_fin_five,low] at hg ⊢ <;> aesop
  refine ⟨base,low,scalar_inventory_from_coverage hX hload base hb low hlow hq hcover,?_,hq⟩
  funext i
  fin_cases i <;> simp [low,hX0,hX1,hX2,hX3]

theorem extract_double_double
    {B : Finset Good} {X : Agent → Finset Good}
    (hX : PartialCoreState B X) (hload : physicalLoad X = 8)
    (h0 : (X 0).card = 3) (h1 : (X 1).card = 3)
    (h2 : (X 2).card = 1) (h3 : (X 3).card = 1) :
    ∃ base : Agent → Good, ∃ low : Fin 5 → Good,
      ScalarInventory B base low ∧
      X = ![{base 0,low 0,low 1},{base 1,low 2,low 3},{base 2},{base 3}] ∧
      ∀ i, low 4 ∉ X i := by
  classical
  obtain ⟨base,hb⟩ := hX.exists_core_labels
  obtain ⟨a,b,ha,hb',hX0⟩ := core_packet_three (X 0) (base 0) (hb 0).2 h0
  obtain ⟨c,d,hc,hd,hX1⟩ := core_packet_three (X 1) (base 1) (hb 1).2 h1
  have hX2 := core_packet_one (X 2) (base 2) (hb 2).2 h2
  have hX3 := core_packet_one (X 3) (base 3) (hb 3).2 h3
  obtain ⟨q,hq⟩ := hX.exists_free (by omega)
  let low : Fin 5 → Good := ![a,b,c,d,q]
  have hlow : ∀ k, low k ∉ B := by
    intro k
    fin_cases k
    · exact hX.tail_outside base hb 0 a ha
    · exact hX.tail_outside base hb 0 b hb'
    · exact hX.tail_outside base hb 1 c hc
    · exact hX.tail_outside base hb 1 d hd
    · exact hX.free_not_core hq
  have hcover : ∀ i, X i ⊆ insert (base i) ((Finset.univ : Finset (Fin 5)).image low) := by
    intro i g hg
    fin_cases i <;> simp [hX0,hX1,hX2,hX3,image_fin_five,low] at hg ⊢ <;> aesop
  refine ⟨base,low,scalar_inventory_from_coverage hX hload base hb low hlow hq hcover,?_,hq⟩
  funext i
  fin_cases i <;> simp [low,hX0,hX1,hX2,hX3]

end Pro22TwoClans

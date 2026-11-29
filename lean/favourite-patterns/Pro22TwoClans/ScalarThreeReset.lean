import Pro22TwoClans.ScalarCrossReset

/-!
# Three singly padded source restoration

The pinned four-used-restoration construction on a quote path from the
bare nonsource to an old predecessor. Ownership of the physical cores
changes; each internal source keeps its own physical pad.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem assemble_partial_core_state
    (B : Finset Good) (b : Agent → Good) (T : Agent → Finset Good)
    (hb : ∀ i, b i ∈ B) (hbinj : Function.Injective b)
    (hcover : ∀ g ∈ B, ∃ i, b i = g)
    (havoid : ∀ i g, g ∈ T i → g ∉ B)
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) :
    PartialCoreState B (fun i => insert (b i) (T i)) := by
  constructor
  · intro i
    refine ⟨b i,⟨hb i,Finset.mem_insert_self _ _⟩,?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc.2 with h | h
    · exact h
    · exact False.elim (havoid i c h hc.1)
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg with h | h <;>
      rcases Finset.mem_insert.mp hg' with h' | h'
    · exact hij (hbinj (h.symm.trans h'))
    · exact havoid j g h' (h.symm ▸ hb i)
    · exact havoid i g h (h'.symm ▸ hb j)
    · exact Finset.disjoint_left.mp (hdis i j hij) h h'
  · intro g hg
    obtain ⟨i,hi⟩ := hcover g hg
    exact ⟨i,by simp [hi]⟩

theorem PartialCoreState.cores_injective
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    (b : Agent → Good) (hbX : ∀ i, b i ∈ X i) : Function.Injective b := by
  intro i j he
  by_contra hij
  exact Finset.disjoint_left.mp (hX.disjoint i j hij) (hbX i) (he.symm ▸ hbX j)

theorem PartialCoreState.cores_cover
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    (b : Agent → Good) (hbB : ∀ i, b i ∈ B) (hbX : ∀ i, b i ∈ X i) :
    ∀ g ∈ B, ∃ i, b i = g := by
  intro g hg
  obtain ⟨i,hi⟩ := hX.coreOwned g hg
  exact ⟨i,(hX.cores i).unique ⟨hbB i,hbX i⟩ ⟨hg,hi⟩⟩

theorem scalar_pair_core_paid
    (w : Valuation) (X : Agent → Finset Good) (hE : LiteralEFX w X)
    (r : Agent) (c p : Good) (hcp : c ≠ p) (hpacket : X r = {c,p}) :
    ∀ i, w i c ≤ value w i (X i) := by
  intro i
  have hp : p ∈ X r := by simp [hpacket]
  have hh := hE i r p hp
  simpa [hpacket,value,hcp,hcp.symm] using hh

theorem scalar_pair_quote_heads
    (w : Valuation) (X : Agent → Finset Good) (hE : LiteralEFX w X)
    (r : Agent) (c p q : Good) (hcp : c ≠ p) (hcq : c ≠ q)
    (hpacket : X r = {c,p}) (hcore : ∀ i, w i q ≤ w i c) :
    OldPaidHeads w X {c,q} := by
  have hpaid := scalar_pair_core_paid w X hE r c p hcp hpacket
  intro i g hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · simpa [value,hcq,hcq.symm] using (hcore i).trans (hpaid i)
  · simpa [value,hcq,hcq.symm] using hpaid i

/-- The own physical pad cannot be cheaper than a free low at a singly
padded row of the retained maximum. -/
theorem CoreBoundedMaximum.single_pad_ge_free
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (r : Agent) (c p q : Good) (hcB : c ∈ B) (hpB : p ∉ B)
    (hpacket : X r = {c,p}) (hq : ∀ i, q ∉ X i) :
    w r q ≤ w r p := by
  have hqB := hm.eligible.1.free_not_core hq
  have hcp : c ≠ p := fun h => hpB (h ▸ hcB)
  have hcq : c ≠ q := fun h => hqB (h ▸ hcB)
  by_contra! hlt
  have hdesire : value w r (X r) < value w r (insert c (insert q ∅)) := by
    simpa [hpacket,value,hcp,hcq] using add_lt_add_left hlt (w r c)
  have hheads : OldPaidHeads w X (insert c (insert q ∅)) := by
    simpa using scalar_pair_quote_heads w X hm.eligible.2.1 r c p q hcp hcq hpacket
      (fun i => hpremium i c hcB q hqB)
  exact hm.no_reachable_reset r r c q {p} ∅ hpacket
    (by simpa using hcp) hcq.symm hcB hq hqB (by simp) (by simp)
    hdesire hheads Relation.ReflTransGen.refl

/-- For a singly padded source, every failed append has an actual one-pad
quote whose vetoer lies outside the source's old reachable set. -/
theorem CoreBoundedMaximum.single_source_quote
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (r : Agent) (hr : SeedSource w X r) (c p q : Good)
    (hcB : c ∈ B) (hpB : p ∉ B) (hpacket : X r = {c,p})
    (hq : ∀ i, q ∉ X i) (hbad : ¬ OldPaidHeads w X (insert q (X r))) :
    ∃ i, value w i (X i) < value w i ({c,q} : Finset Good) ∧
      ¬ Relation.ReflTransGen (StrictWholeEnvy w X) r i := by
  classical
  have hqB := hm.eligible.1.free_not_core hq
  have hcp : c ≠ p := fun h => hpB (h ▸ hcB)
  have hcq : c ≠ q := fun h => hqB (h ▸ hcB)
  have hqp : q ≠ p := by
    intro h
    exact hq r (by simp [hpacket,h])
  unfold OldPaidHeads at hbad
  push_neg at hbad
  obtain ⟨i,g,hg,hfail⟩ := hbad
  obtain ⟨Z,_,hsize,⟨j,hdesire⟩,hheads⟩ := exists_literal_source_reset
    w hn X r c q {p} hpacket (by simpa using hcp) (by simpa using hqp)
    hcq.symm (fun i => hpremium i c hcB q hqB) (fun i => le_of_not_gt (hr i))
    ⟨i,g,hg,hfail⟩
  have hZ : Z = ∅ := Finset.card_eq_zero.mp (by simpa using hsize)
  subst Z
  refine ⟨j,by simpa using hdesire,?_⟩
  exact hm.no_reachable_reset r j c q {p} ∅ hpacket (by simpa using hcp) hcq.symm
    hcB hq hqB (by simp) (by simp) hdesire hheads

/-- In a three-source one-pad state, a profitable permutation of the
three padded cores, retaining each row's own physical pad, is impossible. -/
theorem CoreBoundedMaximum.no_padded_core_permutation
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (bare : Agent) (b p : Agent → Good)
    (hb : ∀ i, b i ∈ B) (hp : ∀ i, i ≠ bare → p i ∉ B)
    (hpacket : ∀ i, X i = if i = bare then {b i} else {b i,p i})
    (e : Equiv.Perm Agent) (hebare : e bare = bare)
    (hgain : ∀ i, w i (b i) ≤ w i (b (e i)))
    (hstrict : ∃ i, w i (b i) < w i (b (e i))) : False := by
  classical
  let T : Agent → Finset Good := fun i => if i = bare then ∅ else {p i}
  let Y : Agent → Finset Good := fun i => insert (b (e i)) (T i)
  have hbX (i : Agent) : b i ∈ X i := by
    rw [hpacket]
    split <;> simp
  have hbinj := hm.eligible.1.cores_injective b hbX
  have hcover := hm.eligible.1.cores_cover b hb hbX
  have havoid (i : Agent) (g : Good) (hg : g ∈ T i) : g ∉ B := by
    by_cases hi : i = bare
    · simp [T,hi] at hg
    · have hgp : g = p i := by simpa [T,hi] using hg
      simpa [hgp] using hp i hi
  have hsub (i : Agent) : T i ⊆ X i := by
    intro g hg
    rw [hpacket]
    by_cases hi : i = bare
    · simp [T,hi] at hg
    · simp only [hi,ite_false]
      exact Finset.mem_insert_of_mem (by simpa [T,hi] using hg)
  have hdis (i j : Agent) (hij : i ≠ j) : Disjoint (T i) (T j) :=
    Finset.disjoint_left.mpr (fun _ hi hj =>
      Finset.disjoint_left.mp (hm.eligible.1.disjoint i j hij) (hsub i hi) (hsub j hj))
  have hY : PartialCoreState B Y := assemble_partial_core_state B (fun i => b (e i)) T
    (fun i => hb (e i)) (hbinj.comp e.injective)
    (fun g hg => by obtain ⟨i,hi⟩ := hcover g hg; exact ⟨e.symm i,by simpa using hi⟩)
    havoid hdis
  have hXval (i : Agent) : value w i (X i) = w i (b i) + value w i (T i) := by
    have heq : X i = insert (b i) (T i) := by
      rw [hpacket]
      by_cases hi : i = bare <;> simp [T,hi]
    rw [heq,value_insert]
    exact fun h => havoid i (b i) h (hb i)
  have hYval (i : Agent) : value w i (Y i) = w i (b (e i)) + value w i (T i) := by
    apply value_insert
    exact fun h => havoid i (b (e i)) h (hb (e i))
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    rw [hXval,hYval]
    simpa only [add_comm] using add_le_add_right (hgain i) (value w i (T i))
  have hload : physicalLoad Y = physicalLoad X := by
    unfold physicalLoad
    apply Finset.sum_congr rfl
    intro i _
    have hne1 : b i ∉ T i := fun h => havoid i (b i) h (hb i)
    have hne2 : b (e i) ∉ T i := fun h => havoid i (b (e i)) h (hb (e i))
    have heq : X i = insert (b i) (T i) := by
      rw [hpacket]
      by_cases hi : i = bare <;> simp [T,hi]
    simp only [Y,heq,Finset.card_insert_of_notMem hne1,Finset.card_insert_of_notMem hne2]
  have hE : LiteralEFX w Y := by
    intro i j g hg
    by_cases hj : j = bare
    · subst j
      have hYbare : Y bare = {b bare} := by simp [Y,T,hebare]
      rw [hYbare] at hg ⊢
      have hgb : g = b bare := Finset.mem_singleton.mp hg
      subst g
      simpa using value_nonnegative w hn i (Y i)
    · have hej : e j ≠ bare := by
        intro h
        exact hj (e.injective (h.trans hebare.symm))
      have hcore := scalar_pair_core_paid w X hm.eligible.2.1 (e j) (b (e j)) (p (e j))
        (fun h => hp (e j) hej (h ▸ hb (e j))) (by simp [hpacket,hej])
      have hbp : b (e j) ≠ p j := fun h => hp j hj (h ▸ hb (e j))
      have hYj : Y j = {b (e j),p j} := by simp [Y,T,hj]
      rw [hYj] at hg ⊢
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · have hh := (hpremium i (b (e j)) (hb (e j)) (p j) (hp j hj)).trans
          ((hcore i).trans (hgains i))
        simpa [value,hbp,hbp.symm] using hh
      · simpa [value,hbp,hbp.symm] using (hcore i).trans (hgains i)
  apply hm.no_strict_receipt hY hE (by rw [hload]; exact hm.eligible.2.2.1) hgains
  obtain ⟨i,hi⟩ := hstrict
  refine ⟨i,?_⟩
  rw [hXval,hYval]
  simpa only [add_comm] using add_lt_add_right hi (value w i (T i))

/-- An actual one-pad quote at a padded target. -/
def ScalarSimpleQuote (w : Valuation) (X : Agent → Finset Good)
    (bare : Agent) (b : Agent → Good) (q : Good) (i j : Agent) : Prop :=
  j ≠ bare ∧ value w i (X i) < value w i ({b j,q} : Finset Good)

private theorem scalar_quote_base_price
    (w : Valuation) (B : Finset Good) (X : Agent → Finset Good)
    (bare : Agent) (b p : Agent → Good) (q : Good)
    (hb : ∀ i, b i ∈ B) (hp : ∀ i, i ≠ bare → p i ∉ B) (hqB : q ∉ B)
    (hpacket : ∀ i, X i = if i = bare then {b i} else {b i,p i})
    (hpad : ∀ i, i ≠ bare → w i q ≤ w i (p i))
    {i j : Agent} (hi : i ≠ bare) (hd : ScalarSimpleQuote w X bare b q i j) :
    w i (b i) < w i (b j) := by
  have hbp : b i ≠ p i := fun h => hp i hi (h ▸ hb i)
  have hbq : b j ≠ q := fun h => hqB (h ▸ hb j)
  have hh := hd.2
  simp only [hpacket i,hi,ite_false] at hh
  simp [value,hbp,hbq] at hh
  linarith [hpad i hi]

private theorem scalar_chain_nodes
    (R : Agent → Agent → Prop) (P : Agent → Prop)
    (hnext : ∀ i j, R i j → P j) (s : Agent) (L : List Agent)
    (hs : P s) (hc : List.IsChain R (s :: L)) :
    ∀ i, i ∈ s :: L → P i := by
  induction L generalizing s with
  | nil =>
    intro i hi
    have his : i = s := by simpa using hi
    simpa [his] using hs
  | cons t L ih =>
    obtain ⟨hst,hrest⟩ := List.isChain_cons_cons.mp hc
    intro i hi
    rcases List.mem_cons.mp hi with his | hit
    · simpa [his] using hs
    · exact ih t (hnext s t hst) hrest i hit

/-- Source-owner quote cycles cannot survive: exchanging just their
physical cores while retaining their own pads strictly improves receipts. -/
theorem CoreBoundedMaximum.simple_quote_acyclic
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (bare : Agent) (b p : Agent → Good) (q : Good)
    (hb : ∀ i, b i ∈ B) (hp : ∀ i, i ≠ bare → p i ∉ B)
    (hpacket : ∀ i, X i = if i = bare then {b i} else {b i,p i})
    (hq : ∀ i, q ∉ X i) :
    ∀ i, ¬ Relation.TransGen (ScalarSimpleQuote w X bare b q) i i := by
  let D := ScalarSimpleQuote w X bare b q
  have hqB := hm.eligible.1.free_not_core hq
  have hpad (i : Agent) (hi : i ≠ bare) : w i q ≤ w i (p i) :=
    hm.single_pad_ge_free hpremium i (b i) (p i) q (hb i) (hp i hi)
      (by simp [hpacket,hi]) hq
  have hprice {i j : Agent} (hi : i ≠ bare) (hd : D i j) : w i (b i) < w i (b j) :=
    scalar_quote_base_price w B X bare b p q hb hp hqB hpacket hpad hi hd
  intro i h
  cases h with
  | single hd =>
    exact lt_irrefl _ (hprice hd.1 hd)
  | @tail j _ hr hd =>
    have hi : i ≠ bare := hd.1
    have hij : i ≠ j := by
      intro hh
      subst j
      exact lt_irrefl _ (hprice hi hd)
    obtain ⟨L,hL,hchain,hlast⟩ := simple_chain_of_transGen hr hij
    have hnodes : ∀ k, k ∈ i :: L → k ≠ bare :=
      scalar_chain_nodes D (fun k => k ≠ bare) (fun _ _ h => h.1) i L hi hchain
    have hnoBare : bare ∉ i :: L := fun h => hnodes bare h rfl
    let e := pathPerm i L
    have heBare : e bare = bare := pathPerm_fix_outside i L bare hnoBare
    have hclose : D (L.getLastD i) i := by simpa only [hlast] using hd
    have hlastN : L.getLastD i ≠ bare := hnodes _ (scalar_path_last_mem i L)
    have hgains (k : Agent) : w k (b k) ≤ w k (b (e k)) := by
      by_cases hk : k = L.getLastD i
      · subst k
        simpa only [e,pathPerm_last] using (hprice hlastN hclose).le
      by_cases hm : k ∈ i :: L
      · exact (hprice (hnodes k hm)
          (pathPerm_relation_before_last D i L hL hchain k hm hk)).le
      · have hfix := pathPerm_fix_outside i L k hm
        simp [e,hfix]
    apply hm.no_padded_core_permutation hn hpremium bare b p hb hp hpacket e heBare hgains
    refine ⟨L.getLastD i,?_⟩
    simpa only [e,pathPerm_last] using hprice hlastN hclose

/-- With an acyclic quote graph and a quote entering every padded target,
the bare row reaches every target along actual quote edges. -/
theorem scalar_quote_path_from_bare
    (D : Agent → Agent → Prop) (bare : Agent)
    (hacyclic : ∀ i, ¬ Relation.TransGen D i i)
    (hincoming : ∀ i, i ≠ bare → ∃ j, D j i) (i : Agent) :
    Relation.ReflTransGen D bare i := by
  let R := Relation.TransGen D
  have : IsTrans Agent R := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
  have : Std.Irrefl R := ⟨hacyclic⟩
  have hw : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  refine hw.induction (C := fun i => Relation.ReflTransGen D bare i) i ?_
  intro j ih
  by_cases hj : j = bare
  · subst j
    exact Relation.ReflTransGen.refl
  · obtain ⟨k,hk⟩ := hincoming j hj
    exact Relation.ReflTransGen.tail (ih k (Relation.TransGen.single hk)) hk

/-- The actual three-source turnover: the bare row gets the first quoted
core with the free low; internal sources keep their own old physical pads;
the final old predecessor receives the entire bare core. Exactly three
physical lows remain assigned, and every moved receipt strictly increases. -/
theorem CoreBoundedMaximum.no_quote_path_to_bare_predecessor
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower 7 X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (bare M : Agent) (hM : M ≠ bare) (b p : Agent → Good) (q : Good)
    (hb : ∀ i, b i ∈ B) (hp : ∀ i, i ≠ bare → p i ∉ B)
    (hpacket : ∀ i, X i = if i = bare then {b i} else {b i,p i})
    (hq : ∀ i, q ∉ X i) (hpred : StrictWholeEnvy w X M bare)
    (L : List Agent) (hL : (bare :: L).Nodup)
    (hchain : List.IsChain (ScalarSimpleQuote w X bare b q) (bare :: L))
    (hlast : L.getLastD bare = M) : False := by
  classical
  let e := pathPerm bare L
  let d : Agent → Good := fun i => if i = bare then q else p i
  let T : Agent → Finset Good := fun i => if i = M then ∅ else {d i}
  let Y : Agent → Finset Good := fun i => insert (b (e i)) (T i)
  have heM : e M = bare := by
    dsimp [e]
    rw [← hlast,pathPerm_last]
  have hqB := hm.eligible.1.free_not_core hq
  have hbX (i : Agent) : b i ∈ X i := by rw [hpacket]; split <;> simp
  have hpX (i : Agent) (hi : i ≠ bare) : p i ∈ X i := by simp [hpacket,hi]
  have hbinj := hm.eligible.1.cores_injective b hbX
  have hcover := hm.eligible.1.cores_cover b hb hbX
  have hdB (i : Agent) : d i ∉ B := by
    by_cases hi : i = bare
    · simpa [d,hi] using hqB
    · simpa [d,hi] using hp i hi
  have havoid (i : Agent) (g : Good) (hg : g ∈ T i) : g ∉ B := by
    by_cases hi : i = M
    · simp [T,hi] at hg
    · have hgD : g = d i := by simpa [T,hi] using hg
      simpa [hgD] using hdB i
  have hdis (i j : Agent) (hij : i ≠ j) : Disjoint (T i) (T j) := by
    apply Finset.disjoint_left.mpr
    intro g hgi hgj
    have hiM : i ≠ M := by intro he; simp [T,he] at hgi
    have hjM : j ≠ M := by intro he; simp [T,he] at hgj
    have hgiD : g = d i := by simpa [T,hiM] using hgi
    have hgjD : g = d j := by simpa [T,hjM] using hgj
    by_cases hi : i = bare
    · subst i
      have hj : j ≠ bare := hij.symm
      have hgq : g = q := by simpa [d] using hgiD
      have hgp : g = p j := by simpa [d,hj] using hgjD
      exact hq j ((hgq.symm.trans hgp).symm ▸ hpX j hj)
    by_cases hj : j = bare
    · subst j
      have hgq : g = q := by simpa [d] using hgjD
      have hgp : g = p i := by simpa [d,hi] using hgiD
      exact hq i ((hgq.symm.trans hgp).symm ▸ hpX i hi)
    · have hgpI : g = p i := by simpa [d,hi] using hgiD
      have hgpJ : g = p j := by simpa [d,hj] using hgjD
      exact Finset.disjoint_left.mp (hm.eligible.1.disjoint i j hij)
        (hgpI.symm ▸ hpX i hi) (hgpJ.symm ▸ hpX j hj)
  have hY : PartialCoreState B Y := assemble_partial_core_state B (fun i => b (e i)) T
    (fun i => hb (e i)) (hbinj.comp e.injective)
    (fun g hg => by obtain ⟨i,hi⟩ := hcover g hg; exact ⟨e.symm i,by simpa using hi⟩)
    havoid hdis
  have hYM : Y M = {b bare} := by simp [Y,T,heM]
  have hYi (i : Agent) (hi : i ≠ M) : Y i = {b (e i),d i} := by simp [Y,T,hi]
  have hcard (i : Agent) : (Y i).card = if i = M then 1 else 2 := by
    by_cases hi : i = M
    · subst i
      simp [hYM]
    · have hne : b (e i) ≠ d i := fun h => hdB i (h ▸ hb (e i))
      simp [hYi i hi,hi,Finset.card_insert_of_notMem,hne]
  have hload : physicalLoad Y = 7 := by
    unfold physicalLoad
    simp_rw [hcard]
    fin_cases M <;> simp [Fin.sum_univ_four]
  have hpad (i : Agent) (hi : i ≠ bare) : w i q ≤ w i (p i) :=
    hm.single_pad_ge_free hpremium i (b i) (p i) q (hb i) (hp i hi)
      (by simp [hpacket,hi]) hq
  have hMstrict : value w M (X M) < value w M (Y M) := by
    have hh := hpred
    change value w M (X M) < value w M (X bare) at hh
    simpa [hYM,hpacket bare] using hh
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    by_cases hiM : i = M
    · subst i
      exact hMstrict.le
    by_cases himem : i ∈ bare :: L
    · have hilast : i ≠ L.getLastD bare := fun h => hiM (h.trans hlast)
      have hquote := pathPerm_relation_before_last
        (ScalarSimpleQuote w X bare b q) bare L hL hchain i himem hilast
      have hbq : b (e i) ≠ q := fun h => hqB (h ▸ hb (e i))
      by_cases hi : i = bare
      · subst i
        have hvalue : Y bare = {b (e bare),q} := by simp [hYi bare hiM,d]
        simpa [hvalue] using hquote.2.le
      · have hbp : b (e i) ≠ p i := fun h => hp i hi (h ▸ hb (e i))
        have hqp : value w i ({b (e i),q} : Finset Good) ≤ value w i (Y i) := by
          rw [hYi i hiM]
          simpa [d,hi,value,hbp,hbq] using add_le_add_left (hpad i hi) (w i (b (e i)))
        exact hquote.2.le.trans hqp
    · have hefix : e i = i := pathPerm_fix_outside bare L i himem
      have hi : i ≠ bare := fun h => himem (List.mem_cons.mpr (Or.inl h))
      have hsame : Y i = X i := by simp [hYi i hiM,hefix,d,hi,hpacket]
      rw [hsame]
  have hE : LiteralEFX w Y := by
    intro i j g hg
    by_cases hj : j = M
    · subst j
      rw [hYM] at hg ⊢
      have hgb : g = b bare := Finset.mem_singleton.mp hg
      subst g
      simpa using value_nonnegative w hn i (Y i)
    · have hej : e j ≠ bare := by
        intro h
        exact hj (e.injective (h.trans heM.symm))
      have hcore := scalar_pair_core_paid w X hm.eligible.2.1 (e j) (b (e j)) (p (e j))
        (fun h => hp (e j) hej (h ▸ hb (e j))) (by simp [hpacket,hej])
      have hbd : b (e j) ≠ d j := fun h => hdB j (h ▸ hb (e j))
      rw [hYi j hj] at hg ⊢
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · have hh := (hpremium i (b (e j)) (hb (e j)) (d j) (hdB j)).trans
          ((hcore i).trans (hgains i))
        simpa [value,hbd,hbd.symm] using hh
      · simpa [value,hbd,hbd.symm] using (hcore i).trans (hgains i)
  exact hm.no_strict_receipt hY hE (by rw [hload]) hgains ⟨M,hMstrict⟩

/-- Full restoration in the normalized three singly padded source sector.
The quote graph, core cycle exclusion, and final own-pad turnover are all
proved inside this route; no three-source completion theorem is assumed. -/
theorem CoreBoundedMaximum.three_single_sources_restore_four
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower 7 X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (bare : Agent) (b p : Agent → Good)
    (hb : ∀ i, b i ∈ B) (hp : ∀ i, i ≠ bare → p i ∉ B)
    (hpacket : ∀ i, X i = if i = bare then {b i} else {b i,p i})
    (hsource : ∀ i, i ≠ bare → SeedSource w X i)
    (hbare : ¬ SeedSource w X bare) :
    ∃ Y, PartialCoreState B Y ∧ LiteralEFX w Y ∧ physicalLoad Y = 8 ∧
      ∀ i, value w i (X i) ≤ value w i (Y i) := by
  classical
  obtain ⟨q,hq⟩ := hm.eligible.1.exists_free (by have := hm.eligible.2.2.1; omega)
  have hsome : ∃ s, s ≠ bare ∧ OldPaidHeads w X (insert q (X s)) := by
    by_contra! hfail
    let D := ScalarSimpleQuote w X bare b q
    have hincoming (s : Agent) (hs : s ≠ bare) : ∃ i, D i s := by
      obtain ⟨i,hi,_⟩ := hm.single_source_quote hn hpremium s (hsource s hs)
        (b s) (p s) q (hb s) (hp s hs) (by simp [hpacket,hs]) hq (hfail s hs)
      exact ⟨i,hs,hi⟩
    have hacyclic : ∀ i, ¬ Relation.TransGen D i i :=
      hm.simple_quote_acyclic hn hpremium bare b p q hb hp hpacket hq
    have hpred : ∃ M, StrictWholeEnvy w X M bare := by
      by_contra! h
      exact hbare h
    obtain ⟨M,hMpred⟩ := hpred
    have hM : M ≠ bare := by
      intro h
      subst M
      exact lt_irrefl _ hMpred
    have hreach := scalar_quote_path_from_bare D bare hacyclic hincoming M
    have htrans : Relation.TransGen D bare M := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hreach with he | ht
      · exact False.elim (hM he)
      · exact ht
    obtain ⟨L,hL,hchain,hlast⟩ := simple_chain_of_transGen htrans hM.symm
    exact hm.no_quote_path_to_bare_predecessor hn hpremium bare M hM b p q hb hp
      hpacket hq hMpred L hL hchain hlast
  obtain ⟨s,_,hheads⟩ := hsome
  have hstate := hm.eligible.1.append s q hq
  have hefx := append_literalEFX_of_old_paid_heads w hn X hm.eligible.2.1 s q (hq s) hheads
  have hload := physicalLoad_append X s q (hq s)
  have hgains := append_receipt_mono w hn X s q (hq s)
  have height : physicalLoad X = 7 := by
    by_contra hne
    have hl : physicalLoad (appendFree X s q) ≤ 7 := by
      have := hm.eligible.2.2.1
      omega
    exact hm.no_more_labels hstate hefx hl hgains (by omega)
  exact ⟨appendFree X s q,hstate,hefx,by omega,hgains⟩

end Pro22TwoClans

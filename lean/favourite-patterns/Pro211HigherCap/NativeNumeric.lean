import Pro211HigherCap.Basic

/-!
Numeric physical labels for the C-capped branch:
0=x, 1=y, 2=z, 3/4=native P, 5/6/7/8=outside S.
These are a bijective relabeling of physical goods. The EFX conclusion
uses the checkpoint's original Complete and LiteralEFX definitions.
                                                                   
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

structure NativeNumeric (v : Valuation) : Prop where
  nonnegative : Nonnegative v
  favorites : ∀ i, Favorite v i (threeAnchors 0 1 2 i)
  a_order : v 0 2 ≤ v 0 1
  b_order : v 1 2 ≤ v 1 1
  b_pure : ∀ t : Good, 3 ≤ t.val → v 1 t ≤ v 1 1
  shared_pure : ∀ i : Agent, i = 0 ∨ i = 1 →
    ∀ a b : Good, 3 ≤ a.val → 3 ≤ b.val → a ≠ b →
      v i a + v i b ≤ v i 0
  c_pure : ∀ a b : Good, 3 ≤ a.val → 3 ≤ b.val → a ≠ b →
    v 2 a + v 2 b ≤ v 2 1
  d_top : ∀ a b : Good, 3 ≤ a.val → 3 ≤ b.val → a ≠ b →
    v 3 a + v 3 b ≤ v 3 3 + v 3 4
  d_native : ∀ t : Good, 5 ≤ t.val →
    v 3 t ≤ v 3 3 ∧ v 3 t ≤ v 3 4
  d_paid : v 3 2 < v 3 3 + v 3 4
  shared_outside : ∀ i : Agent, i = 0 ∨ i = 1 →
    ∀ t : Good, 5 ≤ t.val → v i 2 + v i t ≤ v i 0

/-- Transport every actual physical deletion along a goods bijection. -/
theorem unpermute_goods_complete_efx {v : Valuation}
    (e : Equiv.Perm Good)
    (h : HasCompleteEFX (fun i g => v i (e g))) :
    HasCompleteEFX v := by
  classical
  obtain ⟨X,hc,he⟩ := h
  let Y : Agent → Finset Good := fun i => (X i).image e
  have value_image (i : Agent) (S : Finset Good) :
      value v i (S.image e) = value (fun j g => v j (e g)) i S := by
    unfold value
    rw [Finset.sum_image]
    intro a ha b hb hab
    exact e.injective hab
  have image_erase (S : Finset Good) (a : Good) :
      (S.erase a).image e = (S.image e).erase (e a) := by
    ext t
    constructor
    · intro ht
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_erase.mpr
        ⟨fun hab => (Finset.mem_erase.mp hb).1 (e.injective hab),
          Finset.mem_image.mpr ⟨b,Finset.mem_of_mem_erase hb,rfl⟩⟩
    · intro ht
      obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨b,
        Finset.mem_erase.mpr ⟨fun hba => hne (congrArg e hba),hb⟩,rfl⟩
  refine ⟨Y,?_,?_⟩
  · intro g
    obtain ⟨i,hi,hu⟩ := hc (e.symm g)
    refine ⟨i,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨e.symm g,hi,Equiv.apply_symm_apply e g⟩
    · intro j hj
      obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hj
      have ha' : a = e.symm g := by
        apply e.injective
        rw [hea,Equiv.apply_symm_apply]
      exact hu j (ha' ▸ ha)
  · intro i j g hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
    change value v i (((X j).image e).erase (e a)) ≤
      value v i ((X i).image e)
    rw [← image_erase,value_image,value_image]
    exact he i j a ha

theorem native_index_ge (e : Equiv.Perm Good)
    (fixed : ∀ t : Good, t.val < 5 → e t = t)
    {n : ℕ} (hn : n ≤ 5) (t : Good) (ht : n ≤ t.val) :
    n ≤ (e t).val := by
  by_contra h
  have hs : (e t).val < 5 := by omega
  have same : e t = t := e.injective (fixed (e t) hs)
  rw [same] at h
  omega

/-- Rearrange only the outside physical stock; native and anchor labels stay fixed. -/
theorem NativeNumeric.permute {v : Valuation} (h : NativeNumeric v)
    (e : Equiv.Perm Good)
    (fixed : ∀ t : Good, t.val < 5 → e t = t) :
    NativeNumeric (fun i t => v i (e t)) := by
  have e0 : e 0 = 0 := fixed 0 (by decide)
  have e1 : e 1 = 1 := fixed 1 (by decide)
  have e2 : e 2 = 2 := fixed 2 (by decide)
  have e3 : e 3 = 3 := fixed 3 (by decide)
  have e4 : e 4 = 4 := fixed 4 (by decide)
  constructor
  · exact fun i t => h.nonnegative i (e t)
  · intro i t
    have anchor : e (threeAnchors 0 1 2 i) = threeAnchors 0 1 2 i := by
      fin_cases i <;> simp [threeAnchors,e0,e1,e2]
    simpa only [anchor] using h.favorites i (e t)
  · simpa only [e1,e2] using h.a_order
  · simpa only [e1,e2] using h.b_order
  · intro t ht
    simpa only [e1] using h.b_pure (e t) (native_index_ge e fixed (by decide) t ht)
  · intro i hi a b ha hb hab
    have ne : e a ≠ e b := fun he => hab (e.injective he)
    simpa only [e0] using h.shared_pure i hi (e a) (e b)
      (native_index_ge e fixed (by decide) a ha)
      (native_index_ge e fixed (by decide) b hb) ne
  · intro a b ha hb hab
    have ne : e a ≠ e b := fun he => hab (e.injective he)
    simpa only [e1] using h.c_pure (e a) (e b)
      (native_index_ge e fixed (by decide) a ha)
      (native_index_ge e fixed (by decide) b hb) ne
  · intro a b ha hb hab
    have ne : e a ≠ e b := fun he => hab (e.injective he)
    simpa only [e3,e4] using h.d_top (e a) (e b)
      (native_index_ge e fixed (by decide) a ha)
      (native_index_ge e fixed (by decide) b hb) ne
  · intro t ht
    simpa only [e3,e4] using h.d_native (e t)
      (native_index_ge e fixed (by decide) t ht)
  · simpa only [e2,e3,e4] using h.d_paid
  · intro i hi t ht
    simpa only [e0,e2] using h.shared_outside i hi (e t)
      (native_index_ge e fixed (by decide) t ht)

theorem native_ordinary_permute {v : Valuation}
    (ordinary : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (e : Equiv.Perm Good)
    (fixed : ∀ t : Good, t.val < 5 → e t = t) :
    ∀ t : Good, 5 ≤ t.val →
      v 2 (e 2) + v 2 (e t) ≤ v 2 (e 1) := by
  intro t ht
  have e1 : e 1 = 1 := fixed 1 (by decide)
  have e2 : e 2 = 2 := fixed 2 (by decide)
  rw [e1,e2]
  exact ordinary (e t) (native_index_ge e fixed (by decide) t ht)

/-- Normalize after choosing physical outside labels by the original Fin order.
The last three comparisons record decreasing prices at the requested row. -/
theorem exists_native_numeric
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q) (rankRow : Agent) :
    ∃ e : Equiv.Perm Good,
      e 0 = x ∧ e 1 = y ∧ e 2 = z ∧ e 3 = p ∧ e 4 = q ∧
      (∀ t : Good, e t ∈ higherOutside x y z p q ↔ 5 ≤ t.val) ∧
      NativeNumeric (fun i t => v i (e t)) ∧
      v rankRow (e 8) ≤ v rankRow (e 7) ∧
      v rankRow (e 7) ≤ v rankRow (e 6) ∧
      v rankRow (e 6) ≤ v rankRow (e 5) := by
  classical
  let S := higherOutside x y z p q
  have sc : S.card = 4 := h.outside_card
  obtain ⟨g,hg⟩ := exists_firstMax v rankRow S
    (Finset.card_pos.mp (by rw [sc]; decide))
  have kc : (S.erase g).card = 3 := by
    rw [Finset.card_erase_of_mem hg.mem,sc]
  obtain ⟨k,hk⟩ := exists_firstMax v rankRow (S.erase g)
    (Finset.card_pos.mp (by rw [kc]; decide))
  have rc : ((S.erase g).erase k).card = 2 := by
    rw [Finset.card_erase_of_mem hk.mem,kc]
  obtain ⟨r,hr⟩ := exists_firstMax v rankRow ((S.erase g).erase k)
    (Finset.card_pos.mp (by rw [rc]; decide))
  have one : (((S.erase g).erase k).erase r).card = 1 := by
    rw [Finset.card_erase_of_mem hr.mem,rc]
  obtain ⟨s,hsEq⟩ := Finset.card_eq_one.mp one
  have hs : s ∈ ((S.erase g).erase k).erase r := by rw [hsEq]; simp
  have gS : g ∈ S := hg.mem
  have kS : k ∈ S := Finset.mem_of_mem_erase hk.mem
  have rS : r ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr.mem)
  have sS : s ∈ S := Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
  have gk : g ≠ k := (Finset.mem_erase.mp hk.mem).1.symm
  have gr : g ≠ r := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr.mem)).1.symm
  have gs : g ≠ s := (Finset.mem_erase.mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))).1.symm
  have kr : k ≠ r := (Finset.mem_erase.mp hr.mem).1.symm
  have ks : k ≠ s := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hs)).1.symm
  have rs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
  have pL := h.topD.a_mem
  have qL := h.topD.b_mem
  have gL := (Finset.mem_sdiff.mp gS).1
  have kL := (Finset.mem_sdiff.mp kS).1
  have rL := (Finset.mem_sdiff.mp rS).1
  have sL := (Finset.mem_sdiff.mp sS).1
  obtain ⟨px,py,pz⟩ := threeTails_avoids pL
  obtain ⟨qx,qy,qz⟩ := threeTails_avoids qL
  obtain ⟨gx,gy,gz⟩ := threeTails_avoids gL
  obtain ⟨kx,ky,kz⟩ := threeTails_avoids kL
  obtain ⟨rx,ry,rz⟩ := threeTails_avoids rL
  obtain ⟨sx,sy,sz⟩ := threeTails_avoids sL
  have gp : g ≠ p := fun he => (Finset.mem_sdiff.mp gS).2 (by simp [he])
  have gq : g ≠ q := fun he => (Finset.mem_sdiff.mp gS).2 (by simp [he])
  have kp : k ≠ p := fun he => (Finset.mem_sdiff.mp kS).2 (by simp [he])
  have kq : k ≠ q := fun he => (Finset.mem_sdiff.mp kS).2 (by simp [he])
  have rp : r ≠ p := fun he => (Finset.mem_sdiff.mp rS).2 (by simp [he])
  have rq : r ≠ q := fun he => (Finset.mem_sdiff.mp rS).2 (by simp [he])
  have sp : s ≠ p := fun he => (Finset.mem_sdiff.mp sS).2 (by simp [he])
  have sq : s ≠ q := fun he => (Finset.mem_sdiff.mp sS).2 (by simp [he])
  have xy := h.ctx.xy
  have xz := h.ctx.xz
  have yz := h.ctx.yz
  have pq := h.topD.distinct
  let f : Good → Good := ![x,y,z,p,q,g,k,r,s]
  have inj : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      simp_all [f,xy.symm,xz.symm,yz.symm,pq.symm,
        px.symm,py.symm,pz.symm,qx.symm,qy.symm,qz.symm,
        gx.symm,gy.symm,gz.symm,kx.symm,ky.symm,kz.symm,
        rx.symm,ry.symm,rz.symm,sx.symm,sy.symm,sz.symm,
        gp.symm,gq.symm,kp.symm,kq.symm,rp.symm,rq.symm,sp.symm,sq.symm,
        gk.symm,gr.symm,gs.symm,kr.symm,ks.symm,rs.symm]
  let e : Equiv.Perm Good := Equiv.ofBijective f
    ⟨inj,Finite.surjective_of_injective inj⟩
  have outside (t : Good) :
      e t ∈ higherOutside x y z p q ↔ 5 ≤ t.val := by
    fin_cases t
    · change x ∈ higherOutside x y z p q ↔ (5 : ℕ) ≤ 0
      simp [higherOutside,threeTails]
    · change y ∈ higherOutside x y z p q ↔ (5 : ℕ) ≤ 1
      simp [higherOutside,threeTails]
    · change z ∈ higherOutside x y z p q ↔ (5 : ℕ) ≤ 2
      simp [higherOutside,threeTails]
    · change p ∈ higherOutside x y z p q ↔ (5 : ℕ) ≤ 3
      simp [higherOutside,threeTails]
    · change q ∈ higherOutside x y z p q ↔ (5 : ℕ) ≤ 4
      simp [higherOutside,threeTails]
    · change g ∈ S ↔ (5 : ℕ) ≤ 5
      simp [gS]
    · change k ∈ S ↔ (5 : ℕ) ≤ 6
      simp [kS]
    · change r ∈ S ↔ (5 : ℕ) ≤ 7
      simp [rS]
    · change s ∈ S ↔ (5 : ℕ) ≤ 8
      simp [sS]
  have pure (t : Good) (ht : 3 ≤ t.val) : e t ∈ threeTails x y z := by
    fin_cases t
    · change (3 : ℕ) ≤ 0 at ht
      omega
    · change (3 : ℕ) ≤ 1 at ht
      omega
    · change (3 : ℕ) ≤ 2 at ht
      omega
    · exact pL
    · exact qL
    · exact gL
    · exact kL
    · exact rL
    · exact sL
  let w : Valuation := fun i t => v i (e t)
  have prices : NativeNumeric w := by
    constructor
    · exact fun i t => h.ctx.nonnegative i (e t)
    · intro i t
      fin_cases i
      · exact h.ctx.favorites 0 (e t)
      · exact h.ctx.favorites 1 (e t)
      · exact h.ctx.favorites 2 (e t)
      · exact h.ctx.favorites 3 (e t)
    · exact h.a_order
    · exact h.ctx.anchor_order
    · intro t ht
      exact h.ctx.pure_ceiling (e t) (pure t ht)
    · intro i hi a b ha hb hab
      have ne : e a ≠ e b := fun he => hab (e.injective he)
      have sub : ({e a,e b} : Finset Good) ⊆ threeTails x y z :=
        Finset.insert_subset_iff.mpr ⟨pure a ha,Finset.singleton_subset_iff.mpr (pure b hb)⟩
      have size : ({e a,e b} : Finset Good).card = 2 := by
        simp [Finset.card_insert_of_notMem,ne]
      have fact := (h.shared_pure i hi {e a,e b} sub size).le
      rw [value_physical_pair v i ne] at fact
      exact fact
    · intro a b ha hb hab
      have ne : e a ≠ e b := fun he => hab (e.injective he)
      have sub : ({e a,e b} : Finset Good) ⊆ threeTails x y z :=
        Finset.insert_subset_iff.mpr ⟨pure a ha,Finset.singleton_subset_iff.mpr (pure b hb)⟩
      have size : ({e a,e b} : Finset Good).card = 2 := by
        simp [Finset.card_insert_of_notMem,ne]
      have fact := h.capC {e a,e b} sub size
      rw [value_physical_pair v 2 ne] at fact
      exact fact
    · intro a b ha hb hab
      have ne : e a ≠ e b := fun he => hab (e.injective he)
      have sub : ({e a,e b} : Finset Good) ⊆ threeTails x y z :=
        Finset.insert_subset_iff.mpr ⟨pure a ha,Finset.singleton_subset_iff.mpr (pure b hb)⟩
      have size : ({e a,e b} : Finset Good).card = 2 := by
        simp [Finset.card_insert_of_notMem,ne]
      have fact := h.topD.value_maximal sub size
      rw [value_physical_pair v 3 ne,value_physical_pair v 3 h.topD.distinct] at fact
      exact fact
    · intro t ht
      have htS := (outside t).mpr ht
      have htL := (Finset.mem_sdiff.mp htS).1
      have htp : e t ≠ p := fun he =>
        (Finset.mem_sdiff.mp htS).2 (by simp [he])
      exact ⟨h.topD.first (e t) htL,
        h.topD.second (e t) (Finset.mem_erase.mpr ⟨htp,htL⟩)⟩
    · have fact := h.paidD
      rw [value_physical_pair v 3 h.topD.distinct] at fact
      exact fact
    · intro i hi t ht
      exact (h.shared_outside_z i hi (e t) ((outside t).mpr ht)).le
  refine ⟨e,rfl,rfl,rfl,rfl,rfl,outside,prices,?_,?_,?_⟩
  · exact hr.greatest s (Finset.mem_of_mem_erase hs)
  · exact hk.greatest r (Finset.mem_of_mem_erase hr.mem)
  · exact hg.greatest k kS

/-! These macros only expand finite cases and proof-producing arithmetic.
They never change the literal deletion convention or invoke external certificates. -/

macro "native_numeric_facts " h:term : tactic =>
  `(tactic| (
    have := ($h).nonnegative 0 0
    have := ($h).nonnegative 0 1
    have := ($h).nonnegative 0 2
    have := ($h).nonnegative 0 3
    have := ($h).nonnegative 0 4
    have := ($h).nonnegative 0 5
    have := ($h).nonnegative 0 6
    have := ($h).nonnegative 0 7
    have := ($h).nonnegative 0 8
    have := ($h).nonnegative 1 0
    have := ($h).nonnegative 1 1
    have := ($h).nonnegative 1 2
    have := ($h).nonnegative 1 3
    have := ($h).nonnegative 1 4
    have := ($h).nonnegative 1 5
    have := ($h).nonnegative 1 6
    have := ($h).nonnegative 1 7
    have := ($h).nonnegative 1 8
    have := ($h).nonnegative 2 0
    have := ($h).nonnegative 2 1
    have := ($h).nonnegative 2 2
    have := ($h).nonnegative 2 3
    have := ($h).nonnegative 2 4
    have := ($h).nonnegative 2 5
    have := ($h).nonnegative 2 6
    have := ($h).nonnegative 2 7
    have := ($h).nonnegative 2 8
    have := ($h).nonnegative 3 0
    have := ($h).nonnegative 3 1
    have := ($h).nonnegative 3 2
    have := ($h).nonnegative 3 3
    have := ($h).nonnegative 3 4
    have := ($h).nonnegative 3 5
    have := ($h).nonnegative 3 6
    have := ($h).nonnegative 3 7
    have := ($h).nonnegative 3 8
    have := ($h).favorites 0 0
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 0 1
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 0 2
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 0 3
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 0 4
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 0 5
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 0 6
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 0 7
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 0 8
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 1 0
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 1 1
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 1 2
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 1 3
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 1 4
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 1 5
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 1 6
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 1 7
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 1 8
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 2 0
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 2 1
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 2 2
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 2 3
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 2 4
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 2 5
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 2 6
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 2 7
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 2 8
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 3 0
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 3 1
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 3 2
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 3 3
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 3 4
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 3 5
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 3 6
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 3 7
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).favorites 3 8
    dsimp [EFXFourThird.threeAnchors] at this
    have := ($h).a_order
    have := ($h).b_order
    have := ($h).d_paid
    have := ($h).b_pure 3 (by decide)
    have := ($h).b_pure 4 (by decide)
    have := ($h).b_pure 5 (by decide)
    have := ($h).b_pure 6 (by decide)
    have := ($h).b_pure 7 (by decide)
    have := ($h).b_pure 8 (by decide)
    have := ($h).shared_pure 0 (by decide) 3 4 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 3 4 (by decide) (by decide) (by decide)
    have := ($h).c_pure 3 4 (by decide) (by decide) (by decide)
    have := ($h).d_top 3 4 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 3 5 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 3 5 (by decide) (by decide) (by decide)
    have := ($h).c_pure 3 5 (by decide) (by decide) (by decide)
    have := ($h).d_top 3 5 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 3 6 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 3 6 (by decide) (by decide) (by decide)
    have := ($h).c_pure 3 6 (by decide) (by decide) (by decide)
    have := ($h).d_top 3 6 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 3 7 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 3 7 (by decide) (by decide) (by decide)
    have := ($h).c_pure 3 7 (by decide) (by decide) (by decide)
    have := ($h).d_top 3 7 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 3 8 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 3 8 (by decide) (by decide) (by decide)
    have := ($h).c_pure 3 8 (by decide) (by decide) (by decide)
    have := ($h).d_top 3 8 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 4 5 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 4 5 (by decide) (by decide) (by decide)
    have := ($h).c_pure 4 5 (by decide) (by decide) (by decide)
    have := ($h).d_top 4 5 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 4 6 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 4 6 (by decide) (by decide) (by decide)
    have := ($h).c_pure 4 6 (by decide) (by decide) (by decide)
    have := ($h).d_top 4 6 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 4 7 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 4 7 (by decide) (by decide) (by decide)
    have := ($h).c_pure 4 7 (by decide) (by decide) (by decide)
    have := ($h).d_top 4 7 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 4 8 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 4 8 (by decide) (by decide) (by decide)
    have := ($h).c_pure 4 8 (by decide) (by decide) (by decide)
    have := ($h).d_top 4 8 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 5 6 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 5 6 (by decide) (by decide) (by decide)
    have := ($h).c_pure 5 6 (by decide) (by decide) (by decide)
    have := ($h).d_top 5 6 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 5 7 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 5 7 (by decide) (by decide) (by decide)
    have := ($h).c_pure 5 7 (by decide) (by decide) (by decide)
    have := ($h).d_top 5 7 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 5 8 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 5 8 (by decide) (by decide) (by decide)
    have := ($h).c_pure 5 8 (by decide) (by decide) (by decide)
    have := ($h).d_top 5 8 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 6 7 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 6 7 (by decide) (by decide) (by decide)
    have := ($h).c_pure 6 7 (by decide) (by decide) (by decide)
    have := ($h).d_top 6 7 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 6 8 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 6 8 (by decide) (by decide) (by decide)
    have := ($h).c_pure 6 8 (by decide) (by decide) (by decide)
    have := ($h).d_top 6 8 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 0 (by decide) 7 8 (by decide) (by decide) (by decide)
    have := ($h).shared_pure 1 (by decide) 7 8 (by decide) (by decide) (by decide)
    have := ($h).c_pure 7 8 (by decide) (by decide) (by decide)
    have := ($h).d_top 7 8 (by decide) (by decide) (by decide)
    have := (($h).d_native 5 (by decide)).1
    have := (($h).d_native 5 (by decide)).2
    have := ($h).shared_outside 0 (by decide) 5 (by decide)
    have := ($h).shared_outside 1 (by decide) 5 (by decide)
    have := (($h).d_native 6 (by decide)).1
    have := (($h).d_native 6 (by decide)).2
    have := ($h).shared_outside 0 (by decide) 6 (by decide)
    have := ($h).shared_outside 1 (by decide) 6 (by decide)
    have := (($h).d_native 7 (by decide)).1
    have := (($h).d_native 7 (by decide)).2
    have := ($h).shared_outside 0 (by decide) 7 (by decide)
    have := ($h).shared_outside 1 (by decide) 7 (by decide)
    have := (($h).d_native 8 (by decide)).1
    have := (($h).d_native 8 (by decide)).2
    have := ($h).shared_outside 0 (by decide) 8 (by decide)
    have := ($h).shared_outside 1 (by decide) 8 (by decide)
  ))

macro "native_ordinary_facts " ordinary:term : tactic =>
  `(tactic| (
    have := ($ordinary) 5 (by decide)
    have := ($ordinary) 6 (by decide)
    have := ($ordinary) 7 (by decide)
    have := ($ordinary) 8 (by decide)
  ))

open Lean Meta Elab Tactic in
elab "native_row_linarith " hh:term : tactic => withMainContext do
  let h ← Term.elabTerm hh none
  let ht ← whnfR (← inferType h)
  let v := ht.getAppArgs.back!
  let findPrice (e : Expr) := e.find? (fun x =>
    x.isApp && x.getAppNumArgs == 2 && x.getAppFn == v)
  let target ← getMainTarget
  let some price := findPrice target
    | evalTactic (← `(tactic| linarith))
  let row := price.getAppArgs[0]!
  let hyps ← (← getLocalHyps).filterM fun hyp => do
    let p ← inferType hyp
    match findPrice p with
    | none => return false
    | some x => return ← isDefEq row x.getAppArgs[0]!
  let goal ← getMainGoal
  Mathlib.Tactic.Linarith.linarith true hyps.toList {} goal
  replaceMainGoal []


open Lean Meta Elab Tactic in
elab "native_closed_value_facts" : tactic => withMainContext do
  let findClosed (p : Expr) := p.find? (fun e =>
    e.isApp && e.getAppFn.isConstOf ``EFXThirdMethod.Foundation.value &&
      e.getAppNumArgs == 5 &&
      !e.getAppArgs.back!.hasLooseBVars && !e.getAppArgs.back!.hasFVar)
  let mut chosen := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && (findClosed decl.type).isSome then
      chosen := chosen.push (mkIdent decl.userName)
  for id in chosen do
    if (← getGoals).isEmpty then break
    evalTactic (← `(tactic| try simp [EFXThirdMethod.Foundation.value] at $id:ident))

/-- Check every physical deletion in the fixed allocation. -/
macro "native_allocation " h:term " using " X:term : tactic =>
  `(tactic| (
    refine ⟨$X, (by unfold EFXThirdMethod.Foundation.Complete ExistsUnique; decide), ?_⟩
    all_goals native_closed_value_facts
    intro i j g hg
    by_cases hij : i = j
    · subst j
      exact value_erase_le _ ($h).nonnegative i _ g hg
    · fin_cases i <;> fin_cases j
      all_goals try exact (hij rfl).elim
      all_goals simp at hg
      all_goals (repeat' first | subst g | rcases hg with hg | hg)
      all_goals simp [EFXThirdMethod.Foundation.value,EFXFourThird.threeAnchors]
      all_goals first
        | native_row_linarith $h
        | (simp_all [EFXThirdMethod.Foundation.value,EFXFourThird.threeAnchors] <;> linarith)
  ))

end Pro211HigherCap

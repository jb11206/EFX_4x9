import EFXFourThird.PairEntrance

/-! Literal physical row relabeling for the five favorite strata of the
pinned folder 04 proof. Selection ties are never perturbed by this module. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private noncomputable def rowPerm (a b c d : Agent)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Equiv.Perm Agent := by
  let f : Agent → Agent := ![a,b,c,d]
  apply Equiv.ofBijective f
  constructor
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [f, hab.symm, hac.symm, had.symm,
      hbc.symm, hbd.symm, hcd.symm]
  · intro i
    rcases four_rows_cover a b c d hab hac had hbc hbd hcd i with he | he | he | he
    · exact ⟨0, by simpa [f] using he.symm⟩
    · exact ⟨1, by simpa [f] using he.symm⟩
    · exact ⟨2, by simpa [f] using he.symm⟩
    · exact ⟨3, by simpa [f] using he.symm⟩

private theorem rowPerm_apply (a b c d : Agent)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (i : Agent) :
    rowPerm a b c d hab hac had hbc hbd hcd i = (![a,b,c,d] : Agent → Agent) i := rfl

private theorem fourth_row
    (a b c : Agent) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Agent, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  let S : Finset Agent := {a,b,c}
  let T := (Finset.univ : Finset Agent) \ S
  have hcS : S.card = 3 := by simp [S, Finset.card_insert_of_notMem, hab, hac, hbc]
  have hcT : T.card = 1 := by
    unfold T
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hcS]
    decide
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcT
  have hT : d ∈ T := by rw [hd]; exact Finset.mem_singleton_self d
  have hnS := (Finset.mem_sdiff.mp hT).2
  refine ⟨d, ?_, ?_, ?_⟩
  · intro he; exact hnS (by simp [S, ← he])
  · intro he; exact hnS (by simp [S, ← he])
  · intro he; exact hnS (by simp [S, ← he])

/-- The row at index 0 and 1 really share label x; the other selected labels
are physical y and z. This makes the image-cardinality branch usable. -/
theorem normalize_three_favorites (p : Agent → Good) (hp : imageCard p = 3) :
    ∃ (e : Equiv.Perm Agent) (x y z : Good), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (fun i => p (e i)) = ![x,x,y,z] := by
  classical
  let B := (Finset.univ : Finset Agent).image p
  obtain ⟨x,y,z,hxy,hxz,hyz,hB⟩ := Finset.card_eq_three.mp (show B.card = 3 from hp)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (show x ∈ B by simp [hB])
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (show y ∈ B by simp [hB])
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (show z ∈ B by simp [hB])
  have hab : a ≠ b := by intro he; exact hxy (ha.symm.trans (he ▸ hb))
  have hac : a ≠ c := by intro he; exact hxz (ha.symm.trans (he ▸ hc))
  have hbc : b ≠ c := by intro he; exact hyz (hb.symm.trans (he ▸ hc))
  obtain ⟨d, had,hbd,hcd⟩ := fourth_row a b c hab hac hbc
  have hd : p d ∈ B := Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩
  rw [hB, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hd | hd | hd
  · refine ⟨rowPerm a d b c had hab hac hbd.symm hcd.symm hbc, x,y,z,hxy,hxz,hyz,?_⟩
    funext i
    fin_cases i <;> simp [rowPerm_apply, ha,hb,hc,hd]
  · refine ⟨rowPerm b d a c hbd hab.symm hbc had.symm hcd.symm hac, y,x,z,hxy.symm,hyz,hxz,?_⟩
    funext i
    fin_cases i <;> simp [rowPerm_apply, ha,hb,hc,hd]
  · refine ⟨rowPerm c d a b hcd hac.symm hbc.symm had.symm hbd.symm hab, z,x,y,hxz.symm,hyz.symm,hxy,?_⟩
    funext i
    fin_cases i <;> simp [rowPerm_apply, ha,hb,hc,hd]

/-- An actual physical fiber of size three gives normalized 3+1 roles. -/
theorem normalize_triple_fiber (p : Agent → Good) (hp : hasTripleFiber p) :
    ∃ (e : Equiv.Perm Agent) (x y : Good), x ≠ y ∧
      (fun i => p (e i)) = ![x,x,x,y] := by
  classical
  obtain ⟨x,hx⟩ := hp
  let X := (Finset.univ : Finset Agent).filter (fun i => p i = x)
  obtain ⟨a,b,c,hab,hac,hbc,hX⟩ := Finset.card_eq_three.mp (show X.card = 3 from hx)
  obtain ⟨d,had,hbd,hcd⟩ := fourth_row a b c hab hac hbc
  have hmem (i : Agent) : i ∈ X ↔ p i = x := by simp [X]
  have ha := (hmem a).mp (by simp [hX])
  have hb := (hmem b).mp (by simp [hX])
  have hc := (hmem c).mp (by simp [hX])
  have hd : p d ≠ x := by
    intro he
    have hi := (hmem d).mpr he
    simp [hX, had.symm,hbd.symm,hcd.symm] at hi
  refine ⟨rowPerm a b c d hab hac had hbc hbd hcd, x,p d,hd.symm,?_⟩
  funext i
  fin_cases i <;> simp [rowPerm_apply,ha,hb,hc]

/-- Two selected labels with no size-three fiber really have two rows each. -/
theorem normalize_two_pairs (p : Agent → Good)
    (hp : imageCard p = 2) (hnt : ¬ hasTripleFiber p) :
    ∃ (e : Equiv.Perm Agent) (x y : Good), x ≠ y ∧
      (fun i => p (e i)) = ![x,x,y,y] := by
  classical
  let B := (Finset.univ : Finset Agent).image p
  obtain ⟨x,y,hxy,hB⟩ := Finset.card_eq_two.mp (show B.card = 2 from hp)
  let X := (Finset.univ : Finset Agent).filter (fun i => p i = x)
  let Y := (Finset.univ : Finset Agent).filter (fun i => p i = y)
  have hx (i : Agent) : i ∈ X ↔ p i = x := by simp [X]
  have hy (i : Agent) : i ∈ Y ↔ p i = y := by simp [Y]
  have hXpos : 0 < X.card := by
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (show x ∈ B by simp [hB])
    exact Finset.card_pos.mpr ⟨a, (hx a).mpr ha⟩
  have hYpos : 0 < Y.card := by
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (show y ∈ B by simp [hB])
    exact Finset.card_pos.mpr ⟨a, (hy a).mpr ha⟩
  have hd : Disjoint X Y := Finset.disjoint_left.mpr (fun {i} hi hj =>
    hxy (((hx i).mp hi).symm.trans ((hy i).mp hj)))
  have hfour : X.card + Y.card = 4 := by
    have hU : X ∪ Y = Finset.univ := by
      ext i
      have hm : p i ∈ B := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_union, hx, hy, Finset.mem_univ, iff_true]
      exact hm
    rw [← Finset.card_union_of_disjoint hd, hU]
    decide
  have hnx : X.card ≠ 3 := fun h => hnt ⟨x,h⟩
  have hny : Y.card ≠ 3 := fun h => hnt ⟨y,h⟩
  obtain ⟨a,b,hab,hXX⟩ := Finset.card_eq_two.mp (show X.card = 2 by omega)
  obtain ⟨c,d,hcd,hYY⟩ := Finset.card_eq_two.mp (show Y.card = 2 by omega)
  have ha : a ∈ X := by simp [hXX]
  have hb : b ∈ X := by simp [hXX]
  have hc : c ∈ Y := by simp [hYY]
  have he : d ∈ Y := by simp [hYY]
  have neBetween {i j : Agent} (hi : i ∈ X) (hj : j ∈ Y) : i ≠ j := by
    intro hij
    exact (Finset.disjoint_left.mp hd) (hij ▸ hi) hj
  refine ⟨rowPerm a b c d hab (neBetween ha hc) (neBetween ha he)
    (neBetween hb hc) (neBetween hb he) hcd, x,y,hxy,?_⟩
  funext i
  fin_cases i <;> simp [rowPerm_apply,(hx a).mp ha,(hx b).mp hb,(hy c).mp hc,(hy d).mp he]

/-- The 4-shared branch gives one actual physical good used at every row. -/
theorem normalize_all_shared (p : Agent → Good) (hp : imageCard p = 1) :
    ∃ x : Good, ∀ i, p i = x := by
  let B := (Finset.univ : Finset Agent).image p
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show B.card = 1 from hp)
  refine ⟨x,?_⟩
  intro i
  have hm : p i ∈ B := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact Finset.mem_singleton.mp (hx ▸ hm)

/-- Pull the normalized allocation back to the original physical rows. -/
theorem unpermute_rows_complete_efx {v : Valuation} (e : Equiv.Perm Agent)
    (h : HasCompleteEFX (fun i g => v (e i) g)) : HasCompleteEFX v := by
  obtain ⟨X,hc,he⟩ := h
  let Y : Agent → Finset Good := fun i => X (e.symm i)
  refine ⟨Y, ?_, ?_⟩
  · intro g
    obtain ⟨i, hi, hu⟩ := hc g
    refine ⟨e i, by simpa [Y] using hi, ?_⟩
    intro j hj
    have heq : e.symm j = i := hu (e.symm j) hj
    rw [← heq, Equiv.apply_symm_apply]
  · intro i j g hg
    have hh := he (e.symm i) (e.symm j) g hg
    simpa only [Y, value, Equiv.apply_symm_apply] using hh

end EFXFourThird

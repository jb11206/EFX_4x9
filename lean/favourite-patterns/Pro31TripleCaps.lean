import Pro31Widths
import Pro31OmittedAtom

/-!
# The native source holder's triple cap

The source is the section "Use the native source holder's cut with the
old minority pad" of the pinned custody reduction. The omitted atoms
need not be distinct. This module invokes the checkpoint's proved
four-paid-pair theorem when the minority vetoes an actual triple head.

STATUS: UNCHECKED source checkpoint. No Lean replay was available.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird
set_option maxHeartbeats 4000000

theorem triple_atom_le_value {v : Valuation} (hn : Nonnegative v)
    (i : Agent) {S : Finset Good} {g : Good} (hg : g ∈ S) :
    v i g ≤ value v i S := by
  have he := value_erase v i g S hg
  have hn' := value_nonnegative v hn i (S.erase g)
  linarith

theorem triple_complete_precomp
    {X : Agent → Finset Good} (hc : Complete X) (e : Equiv.Perm Agent) :
    Complete (fun i => X (e i)) := by
  intro g
  obtain ⟨i, hi, hu⟩ := hc g
  refine ⟨e.symm i, by simpa using hi, ?_⟩
  intro j hj
  have hj' : e j = i := hu (e j) hj
  exact e.injective (by simpa using hj')

/-- Erasing one physical good from the only triple in a complete
2/2/2/3 allocation produces the exact four-pair portal, provided the
retained receipts are native. -/
theorem triple_seed_by_erasure
    {v : Valuation} (p : Agent → Good) (X : Agent → Finset Good)
    (hc : Complete X) (d : Agent) (g : Good) (hg : g ∈ X d)
    (hwidth : ∀ i, (X i).card = if i = d then 3 else 2)
    (hnative : ∀ i, v i (p i) ≤
      value v i (if i = d then (X i).erase g else X i)) :
    PairSeed v p (fun i => if i = d then (X i).erase g else X i) g := by
  classical
  constructor
  · intro i
    by_cases hi : i = d
    · subst i
      simp only [ite_true, Finset.card_erase_of_mem hg]
      rw [hwidth d]
      simp
    · simpa [hi] using hwidth i
  · intro i
    by_cases hi : i = d
    · simp [hi]
    · simp only [hi, ite_false]
      intro hm
      obtain ⟨j, hj, hu⟩ := hc g
      exact hi ((hu i hm).trans (hu d hg).symm)
  · intro a hag
    obtain ⟨i, hi, hu⟩ := hc a
    refine ⟨i, ?_, ?_⟩
    · by_cases hid : i = d
      · simpa [hid] using Finset.mem_erase.mpr ⟨hag, hi⟩
      · simpa [hid] using hi
    · intro j hj
      apply hu j
      by_cases hjd : j = d
      · simpa [hjd] using Finset.mem_of_mem_erase (by simpa [hjd] using hj)
      · simpa [hjd] using hj
  · exact hnative

theorem triple_native_one_wide
    {v : Valuation} (hn : Nonnegative v) (x y : Good)
    (hf : ∀ i : Agent, Favorite v i (if i = 3 then y else x))
    (X : Agent → Finset Good) (wide : Agent)
    (hnative : ∀ i, v i (if i = 3 then y else x) ≤ value v i (X i))
    (hsmall : ∀ j, j ≠ wide → (X j).card ≤ 2)
    (hwide : ∀ i, i ≠ wide → ∀ g ∈ X wide,
      value v i ((X wide).erase g) ≤ value v i (X i)) :
    LiteralEFX v X := by
  intro i j g hg
  by_cases hij : i = j
  · subst j
    exact value_erase_le v hn i (X i) g hg
  by_cases hj : j = wide
  · subst j
    exact hwide i hij g hg
  exact (small_bundle_head_le_favorite v hn i (if i = 3 then y else x)
    (hf i) (X j) (hsmall j hj) g hg).trans (hnative i)

/-- Any native triple of P+q at A or B completes. If the minority
rejects its actual pair head, that physical pair enters the four-pair
portal with the original native Y and source-holder pair. -/
theorem complete_of_native_source_triple
    {v : Valuation} (hn : Nonnegative v) (x y : Good)
    (hf : ∀ i : Agent, Favorite v i (if i = 3 then y else x))
    (Y P Q : Finset Good)
    (hc : Complete (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good))
    (hY : Y.card = 2) (hyY : y ∈ Y)
    (hP : P.card = 3) (hQ : Q.card = 3)
    (hYA : v 0 x ≤ value v 0 Y)
    (q : Good) (hq : q ∈ Q) (hqP : q ∉ P)
    (hxT : x ∉ insert q P)
    (hRC : v 2 x ≤ value v 2 (Q.erase q))
    (hpair : ∀ i : Agent, i ≠ 3 → ∀ W : Finset Good,
      W ⊆ insert q P → W.card = 2 → value v i W ≤ v i x)
    (i : Agent) (hi : i = 0 ∨ i = 1)
    (t : Good) (ht : t ∈ insert q P)
    (hU : v i x ≤ value v i ((insert q P).erase t)) :
    HasCompleteEFX v := by
  classical
  let T := insert q P
  let U := T.erase t
  let R := Q.erase q
  have hTcard : T.card = 4 := by simp [T, hqP, hP]
  have hUcard : U.card = 3 := by
    rw [Finset.card_erase_of_mem ht, hTcard]
  have hRcard : R.card = 2 := by
    rw [Finset.card_erase_of_mem hq, hQ]
  have hxt : x ≠ t := by
    intro he
    exact hxT (he.symm ▸ ht)
  have hpadcard : ({x,t} : Finset Good).card = 2 := by simp [hxt]
  have hpad (k : Agent) : v k x ≤ value v k ({x,t} : Finset Good) :=
    triple_atom_le_value hn k (Finset.mem_insert_self _ _)
  have hYD : v 3 y ≤ value v 3 Y := triple_atom_le_value hn 3 hyY
  obtain ⟨hcA, hcD, _hcC⟩ := width_recut_partitions hc hq ht
  have hcB : Complete (![({x,t} : Finset Good),U,R,Y] : Agent → Finset Good) := by
    have hh := triple_complete_precomp hcA (Equiv.swap (0 : Agent) 1)
    have heq : (fun k : Agent =>
        (![(insert q P).erase t,({x,t} : Finset Good),Q.erase q,Y] :
          Agent → Finset Good) (Equiv.swap 0 1 k)) =
        (![({x,t} : Finset Good),U,R,Y] : Agent → Finset Good) := by
      funext k
      fin_cases k <;> simp [U, R, T, Equiv.swap_apply_def]
    rwa [heq] at hh
  let X : Agent → Finset Good :=
    if i = 0 then ![U,{x,t},R,Y] else ![{x,t},U,R,Y]
  have hXi : X i = U := by rcases hi with rfl | rfl <;> simp [X]
  have hX3 : X 3 = Y := by rcases hi with rfl | rfl <;> simp [X]
  have hcX : Complete X := by
    rcases hi with rfl | rfl
    · simpa [X, U, R, T] using hcA
    · simpa [X] using hcB
  have hnative : ∀ k, v k (if k = 3 then y else x) ≤ value v k (X k) := by
    intro k
    rcases hi with rfl | rfl <;> fin_cases k
    · exact hU
    · exact hpad 1
    · exact hRC
    · exact hYD
    · exact hpad 0
    · exact hU
    · exact hRC
    · exact hYD
  by_cases hd : ∀ z ∈ U, value v 3 (U.erase z) ≤ value v 3 Y
  · refine ⟨X, hcX, ?_⟩
    apply triple_native_one_wide hn x y hf X i hnative
    · intro k hk
      rcases hi with rfl | rfl <;> fin_cases k <;>
        simp [X, hpadcard, hY, hRcard] at hk ⊢
    · intro k hk z hz
      rw [hXi] at hz ⊢
      by_cases hk3 : k = 3
      · subst k
        rw [hX3]
        exact hd z hz
      have hWsub : U.erase z ⊆ T :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hWcard : (U.erase z).card = 2 := by
        rw [Finset.card_erase_of_mem hz, hUcard]
      have hpaid := hpair k hk3 (U.erase z) hWsub hWcard
      exact hpaid.trans (by simpa [hk3] using hnative k)
  · push_neg at hd
    obtain ⟨z, hz, hveto⟩ := hd
    let Z : Agent → Finset Good := ![Y,{x,t},R,U]
    have hcZ : Complete Z := by simpa [Z, R, U, T] using hcD
    have hZwidth : ∀ k, (Z k).card = if k = 3 then 3 else 2 := by
      intro k
      fin_cases k <;> simp [Z, hY, hpadcard, hRcard, hUcard]
    have hZnative : ∀ k, v k (if k = 3 then y else x) ≤
        value v k (if k = 3 then (Z k).erase z else Z k) := by
      intro k
      fin_cases k
      · exact hYA
      · exact hpad 1
      · exact hRC
      · exact hYD.trans hveto.le
    have hs := triple_seed_by_erasure
      (fun k : Agent => if k = 3 then y else x) Z hcZ 3 z hz hZwidth hZnative
    exact complete_four_paid_pairs hn hf hs

/-- Thus both A and B cap every physical triple of P+q in a surviving
counterexample. This includes weak native triples in the tested return. -/
theorem source_triple_caps
    {v : Valuation} (hn : Nonnegative v) (x y : Good)
    (hf : ∀ i : Agent, Favorite v i (if i = 3 then y else x))
    (hno : ¬ HasCompleteEFX v)
    (Y P Q : Finset Good)
    (hc : Complete (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good))
    (hY : Y.card = 2) (hyY : y ∈ Y)
    (hP : P.card = 3) (hQ : Q.card = 3)
    (hYA : v 0 x ≤ value v 0 Y)
    (q : Good) (hq : q ∈ Q) (hqP : q ∉ P)
    (hxT : x ∉ insert q P)
    (hRC : v 2 x ≤ value v 2 (Q.erase q))
    (hpair : ∀ i : Agent, i ≠ 3 → ∀ W : Finset Good,
      W ⊆ insert q P → W.card = 2 → value v i W ≤ v i x) :
    ∀ i : Agent, (i = 0 ∨ i = 1) → ∀ t ∈ insert q P,
      value v i ((insert q P).erase t) < v i x := by
  intro i hi t ht
  by_contra hbad
  exact hno (complete_of_native_source_triple hn x y hf Y P Q hc hY hyY
    hP hQ hYA q hq hqP hxT hRC hpair i hi t ht (not_lt.mp hbad))

end Pro31ThreeAgainstOne

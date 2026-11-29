import EFXOfficialImports

/-!
# Partial Lean formalization of the independent third EFX method

STATUS: PARTIAL. This file does not prove the unrestricted 3-agent,
8-good theorem in complete-3x8.md.

It proves the entire distinct-favorites branch (including unconditional
3-agent/5-good existence), the nonempty scalar-cut existence theorem,
a generic common-favorite same-side triple repair, and one concrete
final detached-quartet repair. The other common/shared-favorite cases
remain to be formalized. See lean4-status.md for the exact coverage.

Paste this entire file into a Mathlib-enabled Lean 4 playground.
The final #print axioms commands expose the dependencies of the proved
results. No local imports or external proof files are required.
-/

set_option maxHeartbeats 4000000



/-!
# Foundations for the independent third EFX method

Literal EFX tests deletion of every physical good, including goods worth zero.
The anchor-lifting theorem below is the last argument in `premium-picking.md`.
It is valid for any finite bundles and any number of agents.

This file does not prove the unrestricted three-agent/eight-good theorem.
-/

namespace EFXThirdMethod.Foundation

variable {I G : Type*} [DecidableEq G]

def value (v : I → G → ℝ) (i : I) (S : Finset G) : ℝ :=
  ∑ g ∈ S, v i g

def Nonnegative (v : I → G → ℝ) : Prop :=
  ∀ i g, 0 ≤ v i g

def Complete (X : I → Finset G) : Prop :=
  ∀ g, ∃! i, g ∈ X i

/-- There is deliberately no condition `0 < v i g` on the deleted good. -/
def LiteralEFX (v : I → G → ℝ) (X : I → Finset G) : Prop :=
  ∀ i j g, g ∈ X j → value v i ((X j).erase g) ≤ value v i (X i)

def Favorite (v : I → G → ℝ) (i : I) (g : G) : Prop :=
  ∀ h, v i h ≤ v i g

def HasCompleteEFX (v : I → G → ℝ) : Prop :=
  ∃ X, Complete X ∧ LiteralEFX v X

@[simp] theorem value_empty (v : I → G → ℝ) (i : I) :
    value v i ∅ = 0 := by
  simp [value]

theorem value_nonnegative (v : I → G → ℝ) (hn : Nonnegative v)
    (i : I) (S : Finset G) : 0 ≤ value v i S := by
  exact Finset.sum_nonneg (fun g _ => hn i g)

theorem value_insert (v : I → G → ℝ) (i : I) (g : G) (S : Finset G)
    (hg : g ∉ S) :
    value v i (insert g S) = v i g + value v i S := by
  simp [value, hg]

theorem value_erase (v : I → G → ℝ) (i : I) (g : G) (S : Finset G)
    (hg : g ∈ S) :
    value v i S = v i g + value v i (S.erase g) := by
  calc
    value v i S = value v i (insert g (S.erase g)) := by
      rw [Finset.insert_erase hg]
    _ = v i g + value v i (S.erase g) :=
      value_insert v i g (S.erase g) (by simp)

/-- Adding one distinct physical anchor to each tail bundle preserves
completeness, provided the tails partition exactly the non-anchor goods. -/
theorem anchors_complete
    (a : I → G) (T : I → Finset G)
    (hinj : Function.Injective a)
    (havoid : ∀ i j, a i ∉ T j)
    (htail : ∀ g, (∀ i, g ≠ a i) → ∃! i, g ∈ T i) :
    Complete (fun i => insert (a i) (T i)) := by
  classical
  intro g
  by_cases hg : ∃ i, a i = g
  · obtain ⟨i, rfl⟩ := hg
    refine ⟨i, Finset.mem_insert_self _ _, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with he | ht
    · exact (hinj he).symm
    · exact False.elim (havoid i j ht)
  · have hn : ∀ i, g ≠ a i := by
      intro i hi
      exact hg ⟨i, hi.symm⟩
    obtain ⟨i, hi, hu⟩ := htail g hn
    refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with he | ht
    · exact False.elim (hn j he)
    · exact hu j ht

/-- Distinct global favorites lift any literal-EFX tail allocation.

Deleting a rival tail uses the favorite comparison between anchors.
Deleting a rival anchor uses an actual tail atom: tail EFX pays everything
except that atom, and the observer's own favorite pays the atom itself.
No common ranking of the anchors at other observers is required.
-/
theorem favorites_lift_literalEFX
    (v : I → G → ℝ) (a : I → G) (T : I → Finset G)
    (hn : Nonnegative v)
    (hf : ∀ i, Favorite v i (a i))
    (havoid : ∀ i j, a i ∉ T j)
    (hEFX : LiteralEFX v T) :
    LiteralEFX v (fun i => insert (a i) (T i)) := by
  intro i j g hg
  rcases Finset.mem_insert.mp hg with hga | hgt
  · subst g
    have he : (insert (a j) (T j)).erase (a j) = T j := by
      ext b
      simp only [Finset.mem_erase, Finset.mem_insert]
      have ha := havoid j j
      aesop
    rw [he, value_insert v i (a i) (T i) (havoid i i)]
    by_cases hne : (T j).Nonempty
    · obtain ⟨t, ht⟩ := hne
      have htail := hEFX i j t ht
      have hprice := hf i t
      have hsum := value_erase v i t (T j) ht
      linarith
    · have hempty : T j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, value_empty]
      exact add_nonneg (hn i (a i)) (value_nonnegative v hn i (T i))
  · have hag : a j ≠ g := by
      intro h
      apply havoid j j
      simpa [h] using hgt
    have he : (insert (a j) (T j)).erase g = insert (a j) ((T j).erase g) := by
      ext b
      simp only [Finset.mem_erase, Finset.mem_insert]
      aesop
    have haerase : a j ∉ (T j).erase g := by
      intro h
      exact havoid j j (Finset.mem_of_mem_erase h)
    rw [he, value_insert v i (a j) ((T j).erase g) haerase,
      value_insert v i (a i) (T i) (havoid i i)]
    have htail := hEFX i j g hgt
    have hprice := hf i (a j)
    linarith

theorem favorites_lift_complete_literalEFX
    (v : I → G → ℝ) (a : I → G) (T : I → Finset G)
    (hn : Nonnegative v)
    (hf : ∀ i, Favorite v i (a i))
    (hinj : Function.Injective a)
    (havoid : ∀ i j, a i ∉ T j)
    (htail : ∀ g, (∀ i, g ≠ a i) → ∃! i, g ∈ T i)
    (hEFX : LiteralEFX v T) : HasCompleteEFX v := by
  exact ⟨fun i => insert (a i) (T i),
    anchors_complete a T hinj havoid htail,
    favorites_lift_literalEFX v a T hn hf havoid hEFX⟩

/-- The elementary exhaustive split of three chosen physical labels. -/
theorem three_labels_cases (f : Fin 3 → G) :
    (f 0 = f 1 ∧ f 1 = f 2) ∨
    (f 0 = f 1 ∧ f 0 ≠ f 2) ∨
    (f 0 = f 2 ∧ f 0 ≠ f 1) ∨
    (f 1 = f 2 ∧ f 0 ≠ f 1) ∨ Function.Injective f := by
  classical
  by_cases h01 : f 0 = f 1
  · by_cases h12 : f 1 = f 2
    · exact Or.inl ⟨h01, h12⟩
    · exact Or.inr (Or.inl ⟨h01, by simpa [h01] using h12⟩)
  · by_cases h02 : f 0 = f 2
    · exact Or.inr (Or.inr (Or.inl ⟨h02, h01⟩))
    · by_cases h12 : f 1 = f 2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h12, h01⟩)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all

/-- The precise unrestricted goal of folder 03. This declaration is a
proposition, not a proof; the remaining common/shared-favorite cases must
still be formalized to inhabit it. -/
def UnrestrictedThreeAgentsEightGoods : Prop :=
  ∀ v : Fin 3 → Fin 8 → ℝ, Nonnegative v → HasCompleteEFX v

end EFXThirdMethod.Foundation

/-!
# Generic head bounds and a same-side crop repair

Append this section after `Foundation.lean`.
It uses arbitrary physical goods, including goods valued zero.
-/

namespace EFXThirdMethod.Foundation

variable {I G : Type*} [DecidableEq G]

/-- Deleting a physical good never increases a nonnegative additive value. -/
theorem value_erase_le
    (v : I → G → ℝ) (hn : Nonnegative v)
    (i : I) (S : Finset G) (g : G) (hg : g ∈ S) :
    value v i (S.erase g) ≤ value v i S := by
  have he := value_erase v i g S hg
  have hp := hn i g
  linarith

/-- Every actual deletion from a bundle with at most two goods is paid by
one favorite. This includes deletions of zero-valued physical goods. -/
theorem small_bundle_head_le_favorite
    (v : I → G → ℝ) (hn : Nonnegative v)
    (i : I) (e : G) (hf : Favorite v i e)
    (S : Finset G) (hc : S.card ≤ 2)
    (g : G) (hg : g ∈ S) :
    value v i (S.erase g) ≤ v i e := by
  have herase := Finset.card_erase_of_mem hg
  have hcNat : (S.erase g).card ≤ 1 := by omega
  have hcReal : ((S.erase g).card : ℝ) ≤ 1 := by
    exact_mod_cast hcNat
  have he := hn i e
  calc
    value v i (S.erase g) ≤ ∑ _a ∈ S.erase g, v i e := by
      exact Finset.sum_le_sum (fun a _ha => hf a)
    _ = ((S.erase g).card : ℝ) * v i e := by
      simp [nsmul_eq_mul]
    _ ≤ v i e := by
      simpa using mul_le_mul_of_nonneg_right hcReal he

def sameSideAllocation (P Q : Finset G) (e t : G) : Fin 3 → Finset G :=
  ![Q, P.erase t, {e, t}]

/-- The crop repair assigns every physical good exactly once. -/
theorem sameSideAllocation_complete
    (P Q : Finset G) (e t : G)
    (heP : e ∉ P) (heQ : e ∉ Q)
    (hdisj : Disjoint P Q)
    (hcover : ∀ g : G, g = e ∨ g ∈ P ∨ g ∈ Q)
    (ht : t ∈ P) :
    Complete (sameSideAllocation P Q e t) := by
  have htne : t ≠ e := by
    intro h
    exact heP (h ▸ ht)
  have htQ : t ∉ Q := by
    exact Finset.disjoint_left.mp hdisj ht
  intro g
  rcases hcover g with hge | hgP | hgQ
  · subst g
    refine ⟨2, ?_, ?_⟩
    · simp [sameSideAllocation]
    · intro i hi
      fin_cases i <;> simp_all [sameSideAllocation]
  · have hgQ : g ∉ Q := Finset.disjoint_left.mp hdisj hgP
    have hge : g ≠ e := by
      intro h
      exact heP (h ▸ hgP)
    by_cases hgt : g = t
    · subst g
      refine ⟨2, ?_, ?_⟩
      · simp [sameSideAllocation]
      · intro i hi
        fin_cases i <;> simp_all [sameSideAllocation]
    · refine ⟨1, ?_, ?_⟩
      · simpa [sameSideAllocation] using Finset.mem_erase.mpr ⟨hgt, hgP⟩
      · intro i hi
        fin_cases i <;> simp_all [sameSideAllocation]
  · have hgP : g ∉ P := by
      intro hp
      exact Finset.disjoint_left.mp hdisj hp hgQ
    have hge : g ≠ e := by
      intro h
      exact heQ (h ▸ hgQ)
    have hgt : g ≠ t := by
      intro h
      exact hgP (h.symm ▸ ht)
    refine ⟨0, ?_, ?_⟩
    · simpa [sameSideAllocation] using hgQ
    · intro i hi
      fin_cases i <;> simp_all [sameSideAllocation]

/--
Same-side crop repair: row 0 receives Q, row 1 receives the two-good crop
P minus t, and row 2 receives the common favorite together with t.

The two rows that must inspect Q have explicit deletion guards. The first
two rows have favorite-price floors. All other rival bundles have at most
two physical goods, so their deletion tests follow from favorite status.
-/
theorem sameSideAllocation_literalEFX
    (v : Fin 3 → G → ℝ) (hn : Nonnegative v)
    (P Q : Finset G) (e t : G)
    (hf : ∀ i : Fin 3, Favorite v i e)
    (heP : e ∉ P) (ht : t ∈ P) (hPcard : P.card = 3)
    (floorQ : v 0 e ≤ value v 0 Q)
    (floorCrop : v 1 e ≤ value v 1 (P.erase t))
    (guardQ1 : ∀ g ∈ Q, value v 1 (Q.erase g) ≤ v 1 e)
    (guardQ2 : ∀ g ∈ Q, value v 2 (Q.erase g) ≤ v 2 e) :
    LiteralEFX v (sameSideAllocation P Q e t) := by
  have het : e ≠ t := by
    intro h
    exact heP (h.symm ▸ ht)
  have hcCrop : (P.erase t).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ht, hPcard]
  have hcPair : ({e, t} : Finset G).card ≤ 2 := by
    simp [het]
  have floors : ∀ i : Fin 3,
      v i e ≤ value v i (sameSideAllocation P Q e t i) := by
    intro i
    fin_cases i
    · simpa [sameSideAllocation] using floorQ
    · simpa [sameSideAllocation] using floorCrop
    · have hprice := hn (2 : Fin 3) t
      simpa [sameSideAllocation, value, het] using
        (le_add_of_nonneg_right hprice : v 2 e ≤ v 2 e + v 2 t)
  intro i j g hg
  have hfloor := floors i
  fin_cases j
  · have hgQ : g ∈ Q := by simpa [sameSideAllocation] using hg
    fin_cases i
    · simpa [sameSideAllocation] using value_erase_le v hn 0 Q g hgQ
    · simpa [sameSideAllocation] using (guardQ1 g hgQ).trans hfloor
    · simpa [sameSideAllocation] using (guardQ2 g hgQ).trans hfloor
  · have hgCrop : g ∈ P.erase t := by
      simpa [sameSideAllocation] using hg
    have hhead := small_bundle_head_le_favorite v hn i e (hf i)
      (P.erase t) hcCrop g hgCrop
    simpa [sameSideAllocation] using hhead.trans hfloor
  · have hgPair : g ∈ ({e, t} : Finset G) := by
      simpa [sameSideAllocation] using hg
    have hhead := small_bundle_head_le_favorite v hn i e (hf i)
      {e, t} hcPair g hgPair
    simpa [sameSideAllocation] using hhead.trans hfloor

theorem exists_complete_literalEFX_of_same_side_crop
    (v : Fin 3 → G → ℝ) (hn : Nonnegative v)
    (P Q : Finset G) (e t : G)
    (hf : ∀ i : Fin 3, Favorite v i e)
    (heP : e ∉ P) (heQ : e ∉ Q)
    (hdisj : Disjoint P Q)
    (hcover : ∀ g : G, g = e ∨ g ∈ P ∨ g ∈ Q)
    (ht : t ∈ P) (hPcard : P.card = 3)
    (floorQ : v 0 e ≤ value v 0 Q)
    (floorCrop : v 1 e ≤ value v 1 (P.erase t))
    (guardQ1 : ∀ g ∈ Q, value v 1 (Q.erase g) ≤ v 1 e)
    (guardQ2 : ∀ g ∈ Q, value v 2 (Q.erase g) ≤ v 2 e) :
    HasCompleteEFX v := by
  exact ⟨sameSideAllocation P Q e t,
    sameSideAllocation_complete P Q e t heP heQ hdisj hcover ht,
    sameSideAllocation_literalEFX v hn P Q e t hf heP ht hPcard
      floorQ floorCrop guardQ1 guardQ2⟩

/-- A deletion-head bound expressed without a maximum convention for
the empty packet. Every actual physical deletion is included. -/
def HeadBound (v : I → G → ℝ) (i : I) (S : Finset G) (b : ℝ) : Prop :=
  ∀ g ∈ S, value v i (S.erase g) ≤ b

theorem not_headBound_iff (v : I → G → ℝ) (i : I)
    (S : Finset G) (b : ℝ) :
    ¬ HeadBound v i S b ↔ ∃ g ∈ S, b < value v i (S.erase g) := by
  simp [HeadBound, not_le]

/-- The complete same-side triple-debt repair, in arbitrary physical
labels. An unpaid triple head supplies the crop; it is derived inside
the proof rather than supplied as an EFX-existence hypothesis. -/
theorem common_favorite_same_side_triple
    (v : Fin 3 → G → ℝ) (hn : Nonnegative v)
    (P Q : Finset G) (e : G)
    (hf : ∀ i : Fin 3, Favorite v i e)
    (heP : e ∉ P) (heQ : e ∉ Q)
    (hdisj : Disjoint P Q)
    (hcover : ∀ g : G, g = e ∨ g ∈ P ∨ g ∈ Q)
    (hPcard : P.card = 3)
    (floorQ : v 0 e ≤ value v 0 Q)
    (unpaidP : ¬ HeadBound v 1 P (v 1 e))
    (paidQ1 : HeadBound v 1 Q (v 1 e))
    (paidQ2 : HeadBound v 2 Q (v 2 e)) :
    HasCompleteEFX v := by
  obtain ⟨t, ht, hcrop⟩ := (not_headBound_iff v 1 P (v 1 e)).mp unpaidP
  exact exists_complete_literalEFX_of_same_side_crop v hn P Q e t hf
    heP heQ hdisj hcover ht hPcard floorQ hcrop.le paidQ1 paidQ2

end EFXThirdMethod.Foundation

/-!
# Scalar EFX cuts by descending greedy insertion

Append after `Foundation.lean`. The proof removes a cheapest physical good,
recursively cuts the remaining goods, and inserts that good into a lighter
bundle. Empty bundles are chosen first when the other bundle is nonempty.
This proves the scalar-cut existence step used in `complete-3x8.md`,
including ties and zero-valued goods.
-/

namespace EFXThirdMethod.Foundation

variable {I G : Type*} [DecidableEq G]

def ScalarEFX (v : I → G → ℝ) (i : I) (P Q : Finset G) : Prop :=
  (∀ g ∈ P, value v i (P.erase g) ≤ value v i Q) ∧
  (∀ g ∈ Q, value v i (Q.erase g) ≤ value v i P)

def ScalarCut (v : I → G → ℝ) (i : I) (S P Q : Finset G) : Prop :=
  Disjoint P Q ∧ P ∪ Q = S ∧ ScalarEFX v i P Q

theorem scalarCut_swap
    (v : I → G → ℝ) (i : I) (S P Q : Finset G)
    (h : ScalarCut v i S P Q) : ScalarCut v i S Q P := by
  exact ⟨h.1.symm, by simpa [Finset.union_comm] using h.2.1,
    h.2.2.2, h.2.2.1⟩

/-- A cheapest remaining good can be inserted into the lighter bundle. -/
theorem scalarEFX_insert_cheapest
    (v : I → G → ℝ) (hn : Nonnegative v)
    (i : I) (P Q : Finset G) (g : G)
    (hgP : g ∉ P)
    (hmin : ∀ a ∈ P, v i g ≤ v i a)
    (hlower : value v i P ≤ value v i Q)
    (hcut : ScalarEFX v i P Q) :
    ScalarEFX v i (insert g P) Q := by
  constructor
  · intro a ha
    rcases Finset.mem_insert.mp ha with hag | haP
    · subst a
      have he : (insert g P).erase g = P := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_insert]
        aesop
      simpa [he] using hlower
    · have hga : g ≠ a := by
        intro h
        exact hgP (h.symm ▸ haP)
      have he : (insert g P).erase a = insert g (P.erase a) := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_insert]
        aesop
      have hgErase : g ∉ P.erase a := by
        intro h
        exact hgP (Finset.mem_of_mem_erase h)
      rw [he, value_insert v i g (P.erase a) hgErase]
      have hsum := value_erase v i a P haP
      have hprice := hmin a haP
      linarith
  · intro a ha
    rw [value_insert v i g P hgP]
    have hhead := hcut.2 a ha
    have hprice := hn i g
    linarith

/-- Orient a nonempty scalar cut with its lighter side first and a
nonempty second side, resolving zero-value ties in favor of an empty first
side when appropriate. -/
theorem scalarCut_orient
    (v : I → G → ℝ) (hn : Nonnegative v)
    (i : I) (S P Q : Finset G)
    (hS : S.Nonempty) (hcut : ScalarCut v i S P Q) :
    ∃ A B : Finset G, ScalarCut v i S A B ∧
      value v i A ≤ value v i B ∧ B.Nonempty := by
  by_cases hQ : Q.Nonempty
  · by_cases horder : value v i P ≤ value v i Q
    · exact ⟨P, Q, hcut, horder, hQ⟩
    · have hP : P.Nonempty := by
        by_contra hempty
        have hPeq : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
        apply horder
        simpa [hPeq] using value_nonnegative v hn i Q
      refine ⟨Q, P, scalarCut_swap v i S P Q hcut, ?_, hP⟩
      linarith
  · have hQeq : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
    have hPS : P = S := by simpa [hQeq] using hcut.2.1
    have hP : P.Nonempty := by simpa [hPS] using hS
    refine ⟨Q, P, scalarCut_swap v i S P Q hcut, ?_, hP⟩
    simpa [hQeq] using value_nonnegative v hn i P

/-- Every finite set of nonnegative additive goods has a literal scalar
EFX cut. With at least two physical goods both bundles can be nonempty. -/
theorem exists_scalar_cut
    (v : I → G → ℝ) (hn : Nonnegative v)
    (i : I) (S : Finset G) :
    ∃ P Q : Finset G, ScalarCut v i S P Q ∧
      (2 ≤ S.card → P.Nonempty ∧ Q.Nonempty) := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases hS : S.Nonempty
  · obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image S (v i) hS
    by_cases hR : (S.erase g).Nonempty
    · obtain ⟨P, Q, hcut, _⟩ := ih (S.erase g) (Finset.erase_ssubset hg)
      obtain ⟨A, B, hAB, hlower, hB⟩ :=
        scalarCut_orient v hn i (S.erase g) P Q hR hcut
      have hAS : A ⊆ S.erase g := by
        intro a ha
        rw [← hAB.2.1]
        exact Finset.mem_union.mpr (Or.inl ha)
      have hBS : B ⊆ S.erase g := by
        intro a ha
        rw [← hAB.2.1]
        exact Finset.mem_union.mpr (Or.inr ha)
      have hgA : g ∉ A := by
        intro h
        have hnot : g ∉ S.erase g := by simp
        exact hnot (hAS h)
      have hgB : g ∉ B := by
        intro h
        have hnot : g ∉ S.erase g := by simp
        exact hnot (hBS h)
      have hminA : ∀ a ∈ A, v i g ≤ v i a := by
        intro a ha
        exact hmin a (Finset.mem_of_mem_erase (hAS ha))
      have hdisj : Disjoint (insert g A) B := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        rcases Finset.mem_insert.mp ha with hag | haA
        · subst a
          exact hgB hb
        · exact Finset.disjoint_left.mp hAB.1 haA hb
      have hunion : insert g A ∪ B = S := by
        calc
          insert g A ∪ B = insert g (A ∪ B) := by
            ext a
            simp [or_assoc]
          _ = insert g (S.erase g) := by rw [hAB.2.1]
          _ = S := Finset.insert_erase hg
      refine ⟨insert g A, B, ⟨hdisj, hunion, ?_⟩, ?_⟩
      · exact scalarEFX_insert_cheapest v hn i A B g hgA hminA hlower hAB.2.2
      · intro _
        exact ⟨⟨g, Finset.mem_insert_self _ _⟩, hB⟩
    · have hReq : S.erase g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      have hsingle : S = {g} := by
        calc
          S = insert g (S.erase g) := (Finset.insert_erase hg).symm
          _ = {g} := by rw [hReq]; rfl
      refine ⟨{g}, ∅, ?_, ?_⟩
      · simp [ScalarCut, ScalarEFX, value, hsingle]
      · simp [hsingle]
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨∅, ∅, ?_, ?_⟩
    · simp [ScalarCut, ScalarEFX, value, hempty]
    · simp [hempty]

theorem exists_nonempty_scalar_cut
    (v : I → G → ℝ) (hn : Nonnegative v)
    (i : I) (S : Finset G) (hcard : 2 ≤ S.card) :
    ∃ P Q : Finset G, ScalarCut v i S P Q ∧ P.Nonempty ∧ Q.Nonempty := by
  obtain ⟨P, Q, hcut, hne⟩ := exists_scalar_cut v hn i S
  exact ⟨P, Q, hcut, hne hcard⟩

end EFXThirdMethod.Foundation


set_option maxHeartbeats 4000000

/-!
# Complete literal EFX for three agents and five physical goods

This is a direct weak-inequality proof of the five-tail lemma used in
`premium-picking.md`. It does not use perturbation or assume an EFX
existence theorem. If two agents share a favorite x, choose y greatest
among the other four goods at the third agent. Either one of the shared
agents can pay y with two of the three remaining goods, giving a 1/2/2
allocation, or both shared agents can guard that triple from x and y,
giving a 1/1/3 allocation. Distinct favorites give a 1/2/2 allocation
directly. All deletions are of actual goods, including zero-valued goods.
-/

noncomputable section

namespace EFXThirdMethod.FiveGoods

abbrev Good := Fin 5
abbrev Agent := Fin 3
abbrev Valuation := Agent → Good → ℝ
abbrev Allocation := Agent → Finset Good

def value (v : Valuation) (i : Agent) (S : Finset Good) : ℝ :=
  ∑ g ∈ S, v i g

def Complete (X : Allocation) : Prop :=
  ∀ g : Good, ∃! i : Agent, g ∈ X i

def LiteralEFX (v : Valuation) (X : Allocation) : Prop :=
  ∀ (i j : Agent) (g : Good), g ∈ X j →
    value v i ((X j).erase g) ≤ value v i (X i)

def HasCompleteEFX (v : Valuation) : Prop :=
  ∃ X : Allocation, Complete X ∧ LiteralEFX v X

def revalue (p : Equiv.Perm Agent) (q : Equiv.Perm Good)
    (v : Valuation) : Valuation := fun i g => v (p i) (q g)

private theorem value_image (v : Valuation) (i : Agent)
    (q : Equiv.Perm Good) (S : Finset Good) :
    value v i (S.image q) = ∑ g ∈ S, v i (q g) := by
  unfold value
  rw [Finset.sum_image]
  intro a ha b hb hab
  exact q.injective hab

private theorem erase_image (q : Equiv.Perm Good) (S : Finset Good) (g : Good) :
    (S.image q).erase (q g) = (S.erase g).image q := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, y, hy, rfl⟩
    exact ⟨y, ⟨fun h => hne (congrArg q h), hy⟩, rfl⟩
  · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
    exact ⟨fun h => hne (q.injective h), y, hy, rfl⟩

/-- Relabeling agents and physical goods preserves the existence theorem. -/
theorem exists_of_relabel (v : Valuation) (p : Equiv.Perm Agent)
    (q : Equiv.Perm Good) :
    HasCompleteEFX (revalue p q v) → HasCompleteEFX v := by
  rintro ⟨X, hc, he⟩
  let Y : Allocation := fun i => (X (p.symm i)).image q
  have hmem (i : Agent) (g : Good) :
      g ∈ Y i ↔ q.symm g ∈ X (p.symm i) := by
    change g ∈ (X (p.symm i)).image q ↔ _
    constructor
    · rintro hg
      obtain ⟨a, ha, hag⟩ := Finset.mem_image.mp hg
      have heq : a = q.symm g := by
        apply q.injective
        simpa using hag
      simpa [heq] using ha
    · intro hg
      exact Finset.mem_image.mpr ⟨q.symm g, hg, q.apply_symm_apply g⟩
  have hval (i : Agent) (S : Finset Good) :
      value v i (S.image q) = value (revalue p q v) (p.symm i) S := by
    rw [value_image]
    simp only [value, revalue, p.apply_symm_apply]
  refine ⟨Y, ?_, ?_⟩
  · intro g
    obtain ⟨i, hi, hu⟩ := hc (q.symm g)
    refine ⟨p i, (hmem _ _).mpr ?_, ?_⟩
    · simpa using hi
    · intro j hj
      have hij := hu (p.symm j) ((hmem j g).mp hj)
      simpa using congrArg p hij
  · intro i j g hg
    have h := he (p.symm i) (p.symm j) (q.symm g) ((hmem j g).mp hg)
    have herase : (Y j).erase g = ((X (p.symm j)).erase (q.symm g)).image q := by
      simpa only [Y, q.apply_symm_apply] using
        erase_image q (X (p.symm j)) (q.symm g)
    rw [herase, hval]
    change _ ≤ value v i ((X (p.symm i)).image q)
    rw [hval]
    exact h

private def pairsAllocation : Allocation := ![{0}, {1, 2}, {3, 4}]

private theorem pairs_certificate
    (v : Valuation)
    (hn : ∀ (i : Agent) (g : Good), 0 ≤ v i g)
    (hf : ∀ g : Good, v 0 g ≤ v 0 0)
    (h13 : v 1 3 ≤ v 1 1 + v 1 2)
    (h14 : v 1 4 ≤ v 1 1 + v 1 2)
    (h21 : v 2 1 ≤ v 2 3 + v 2 4)
    (h22 : v 2 2 ≤ v 2 3 + v 2 4) : HasCompleteEFX v := by
  refine ⟨pairsAllocation, ?_, ?_⟩
  · unfold Complete ExistsUnique
    decide
  · intro i j g hg
    have hN0 := hn i 0
    have hN1 := hn i 1
    have hN2 := hn i 2
    have hN3 := hn i 3
    have hN4 := hn i 4
    have hF1 := hf 1
    have hF2 := hf 2
    have hF3 := hf 3
    have hF4 := hf 4
    clear hn hf
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      norm_num [pairsAllocation, value] at * <;> linarith

private def tripleAllocation : Allocation := ![{0}, {1}, {2, 3, 4}]

private theorem triple_certificate
    (v : Valuation)
    (hn : ∀ (i : Agent) (g : Good), 0 ≤ v i g)
    (h023 : v 0 2 + v 0 3 ≤ v 0 0)
    (h024 : v 0 2 + v 0 4 ≤ v 0 0)
    (h034 : v 0 3 + v 0 4 ≤ v 0 0)
    (h123 : v 1 2 + v 1 3 ≤ v 1 1)
    (h124 : v 1 2 + v 1 4 ≤ v 1 1)
    (h134 : v 1 3 + v 1 4 ≤ v 1 1) : HasCompleteEFX v := by
  refine ⟨tripleAllocation, ?_, ?_⟩
  · unfold Complete ExistsUnique
    decide
  · intro i j g hg
    have hN0 := hn i 0
    have hN1 := hn i 1
    have hN2 := hn i 2
    have hN3 := hn i 3
    have hN4 := hn i 4
    clear hn
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      norm_num [tripleAllocation, value] at * <;> linarith

private def tail23 : Equiv.Perm Good :=
  Equiv.ofBijective ![0, 2, 3, 1, 4] (by decide)

private def tail24 : Equiv.Perm Good :=
  Equiv.ofBijective ![0, 2, 4, 1, 3] (by decide)

private def tail34 : Equiv.Perm Good :=
  Equiv.ofBijective ![0, 3, 4, 1, 2] (by decide)

private def distinctMap : Equiv.Perm Good :=
  Equiv.ofBijective ![0, 1, 3, 2, 4] (by decide)

private def swapRows : Equiv.Perm Agent :=
  Equiv.ofBijective ![1, 0, 2] (by decide)

/-- Either two tails pay y and the remaining tail, or all three tail
pair sums are strictly below y. No strict ordering of atoms is used. -/
private theorem pair_or_dominant (a b c y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ((y ≤ a + b ∧ c ≤ a + b) ∨
      (y ≤ a + c ∧ b ≤ a + c) ∨
      (y ≤ b + c ∧ a ≤ b + c)) ∨
    (a + b < y ∧ a + c < y ∧ b + c < y) := by
  by_cases hab : y ≤ a + b
  · by_cases hcab : c ≤ a + b
    · exact Or.inl (Or.inl ⟨hab, hcab⟩)
    · left
      right
      left
      constructor <;> linarith
  · by_cases hac : y ≤ a + c
    · by_cases hbac : b ≤ a + c
      · exact Or.inl (Or.inr (Or.inl ⟨hac, hbac⟩))
      · left
        left
        constructor <;> linarith
    · by_cases hbc : y ≤ b + c
      · by_cases habc : a ≤ b + c
        · exact Or.inl (Or.inr (Or.inr ⟨hbc, habc⟩))
        · left
          left
          constructor <;> linarith
      · right
        exact ⟨lt_of_not_ge hab, lt_of_not_ge hac, lt_of_not_ge hbc⟩

private theorem trial_or_dominant
    (v : Valuation)
    (hn : ∀ (i : Agent) (g : Good), 0 ≤ v i g)
    (hf : ∀ g : Good, v 0 g ≤ v 0 0)
    (hy : ∀ g : Good, g ≠ 0 → v 2 g ≤ v 2 1) :
    HasCompleteEFX v ∨
      (v 1 2 + v 1 3 < v 1 1 ∧
       v 1 2 + v 1 4 < v 1 1 ∧
       v 1 3 + v 1 4 < v 1 1) := by
  rcases pair_or_dominant (v 1 2) (v 1 3) (v 1 4) (v 1 1)
      (hn 1 2) (hn 1 3) (hn 1 4) with h | h
  · left
    rcases h with ⟨hyb, hrem⟩ | ⟨hyb, hrem⟩ | ⟨hyb, hrem⟩
    · apply exists_of_relabel v (Equiv.refl Agent) tail23
      apply pairs_certificate
      · exact fun i g => hn i (tail23 g)
      · exact fun g => hf (tail23 g)
      · exact hyb
      · exact hrem
      · change v 2 2 ≤ v 2 1 + v 2 4
        linarith [hy 2 (by decide), hn 2 4]
      · change v 2 3 ≤ v 2 1 + v 2 4
        linarith [hy 3 (by decide), hn 2 4]
    · apply exists_of_relabel v (Equiv.refl Agent) tail24
      apply pairs_certificate
      · exact fun i g => hn i (tail24 g)
      · exact fun g => hf (tail24 g)
      · exact hyb
      · exact hrem
      · change v 2 2 ≤ v 2 1 + v 2 3
        linarith [hy 2 (by decide), hn 2 3]
      · change v 2 4 ≤ v 2 1 + v 2 3
        linarith [hy 4 (by decide), hn 2 3]
    · apply exists_of_relabel v (Equiv.refl Agent) tail34
      apply pairs_certificate
      · exact fun i g => hn i (tail34 g)
      · exact fun g => hf (tail34 g)
      · exact hyb
      · exact hrem
      · change v 2 3 ≤ v 2 1 + v 2 2
        linarith [hy 3 (by decide), hn 2 2]
      · change v 2 4 ≤ v 2 1 + v 2 2
        linarith [hy 4 (by decide), hn 2 2]
  · exact Or.inr h

/-- Two shared favorites, with the third agent's residual favorite fixed
at good 1. The third agent is allowed to value good 0 even more highly. -/
private theorem shared_favorite_at_zero_one
    (v : Valuation)
    (hn : ∀ (i : Agent) (g : Good), 0 ≤ v i g)
    (h0 : ∀ g : Good, v 0 g ≤ v 0 0)
    (h1 : ∀ g : Good, v 1 g ≤ v 1 0)
    (hy : ∀ g : Good, g ≠ 0 → v 2 g ≤ v 2 1) :
    HasCompleteEFX v := by
  rcases trial_or_dominant v hn h0 hy with h | ⟨h123, h124, h134⟩
  · exact h
  · let w := revalue swapRows (Equiv.refl Good) v
    have hwn : ∀ (i : Agent) (g : Good), 0 ≤ w i g :=
      fun i g => hn (swapRows i) g
    have hw0 : ∀ g : Good, w 0 g ≤ w 0 0 := h1
    have hwy : ∀ g : Good, g ≠ 0 → w 2 g ≤ w 2 1 := hy
    rcases trial_or_dominant w hwn hw0 hwy with h | ⟨h023, h024, h034⟩
    · exact exists_of_relabel v swapRows (Equiv.refl Good) h
    · change v 0 2 + v 0 3 < v 0 1 at h023
      change v 0 2 + v 0 4 < v 0 1 at h024
      change v 0 3 + v 0 4 < v 0 1 at h034
      apply triple_certificate v hn
      · linarith [h0 1]
      · linarith [h0 1]
      · linarith [h0 1]
      · exact le_of_lt h123
      · exact le_of_lt h124
      · exact le_of_lt h134

private theorem shared_favorite_at_zero
    (v : Valuation)
    (hn : ∀ (i : Agent) (g : Good), 0 ≤ v i g)
    (h0 : ∀ g : Good, v 0 g ≤ v 0 0)
    (h1 : ∀ g : Good, v 1 g ≤ v 1 0) : HasCompleteEFX v := by
  classical
  let S : Finset Good := Finset.univ.erase 0
  have hS : S.Nonempty := ⟨1, by simp [S]⟩
  obtain ⟨y, hyS, hymax⟩ := Finset.exists_max_image S (v 2) hS
  have hy0 : y ≠ 0 := (Finset.mem_erase.mp hyS).1
  let q : Equiv.Perm Good := Equiv.swap 1 y
  have hq0 : q 0 = 0 := by
    simp [q, Equiv.swap_apply_def, Ne.symm hy0]
  have hq1 : q 1 = y := by simp [q]
  apply exists_of_relabel v (Equiv.refl Agent) q
  apply shared_favorite_at_zero_one
  · exact fun i g => hn i (q g)
  · intro g
    change v 0 (q g) ≤ v 0 (q 0)
    rw [hq0]
    exact h0 (q g)
  · intro g
    change v 1 (q g) ≤ v 1 (q 0)
    rw [hq0]
    exact h1 (q g)
  · intro g hg
    change v 2 (q g) ≤ v 2 (q 1)
    rw [hq1]
    apply hymax (q g)
    have hqg : q g ≠ 0 := by
      intro heq
      apply hg
      apply q.injective
      simpa only [hq0] using heq
    simp [S, hqg]

private theorem distinct_favorites
    (v : Valuation)
    (hn : ∀ (i : Agent) (g : Good), 0 ≤ v i g)
    (h0 : ∀ g : Good, v 0 g ≤ v 0 0)
    (h1 : ∀ g : Good, v 1 g ≤ v 1 1)
    (h2 : ∀ g : Good, v 2 g ≤ v 2 2) : HasCompleteEFX v := by
  apply exists_of_relabel v (Equiv.refl Agent) distinctMap
  apply pairs_certificate
  · exact fun i g => hn i (distinctMap g)
  · exact fun g => h0 (distinctMap g)
  · change v 1 2 ≤ v 1 1 + v 1 3
    linarith [h1 2, hn 1 3]
  · change v 1 4 ≤ v 1 1 + v 1 3
    linarith [h1 4, hn 1 3]
  · change v 2 1 ≤ v 2 2 + v 2 4
    linarith [h2 1, hn 2 4]
  · change v 2 3 ≤ v 2 2 + v 2 4
    linarith [h2 3, hn 2 4]

private def cycleRows : Equiv.Perm Agent :=
  (Equiv.swap 0 1).trans (Equiv.swap 0 2)

private def normalizeAgents (f0 f1 f2 : Good) : Equiv.Perm Agent :=
  if f0 = f1 then Equiv.refl Agent else
  if f0 = f2 then Equiv.swap 1 2 else
  if f1 = f2 then cycleRows else Equiv.refl Agent

private def distinctGoodsMap (f0 f1 f2 : Good) : Equiv.Perm Good :=
  let q0 : Equiv.Perm Good := Equiv.swap 0 f0
  let q1 : Equiv.Perm Good := (Equiv.swap 1 (q0.symm f1)).trans q0
  (Equiv.swap 2 (q1.symm f2)).trans q1

private def normalizeGoods (f0 f1 f2 : Good) : Equiv.Perm Good :=
  if f0 = f1 then Equiv.swap 0 f0 else
  if f0 = f2 then Equiv.swap 0 f0 else
  if f1 = f2 then Equiv.swap 0 f1 else distinctGoodsMap f0 f1 f2

/-- A finite relabeling certificate. This is only a statement about the
125 possible triples of labels; it contains no valuation assumptions. -/
private theorem normalize_spec (f0 f1 f2 : Good) :
    let f : Agent → Good := ![f0, f1, f2]
    let p := normalizeAgents f0 f1 f2
    let q := normalizeGoods f0 f1 f2
    (f (p 0) = q 0 ∧ f (p 1) = q 1 ∧ f (p 2) = q 2) ∨
    (f (p 0) = q 0 ∧ f (p 1) = q 0) := by
  fin_cases f0 <;> fin_cases f1 <;> fin_cases f2 <;> decide

/-- Every three nonnegative additive valuations on five distinct
physical goods admit a complete literal EFX allocation. -/
theorem exists_complete_efx
    (v : Valuation)
    (hnonneg : ∀ (i : Agent) (g : Good), 0 ≤ v i g) :
    HasCompleteEFX v := by
  classical
  obtain ⟨f0, _, hf0⟩ := Finset.exists_max_image
    (Finset.univ : Finset Good) (v 0) (by simp)
  obtain ⟨f1, _, hf1⟩ := Finset.exists_max_image
    (Finset.univ : Finset Good) (v 1) (by simp)
  obtain ⟨f2, _, hf2⟩ := Finset.exists_max_image
    (Finset.univ : Finset Good) (v 2) (by simp)
  let f : Agent → Good := ![f0, f1, f2]
  have hf (i : Agent) (g : Good) : v i g ≤ v i (f i) := by
    fin_cases i
    · exact hf0 g (by simp)
    · exact hf1 g (by simp)
    · exact hf2 g (by simp)
  let p := normalizeAgents f0 f1 f2
  let q := normalizeGoods f0 f1 f2
  let w := revalue p q v
  have hwn : ∀ (i : Agent) (g : Good), 0 ≤ w i g :=
    fun i g => hnonneg (p i) (q g)
  have hs :
      (f (p 0) = q 0 ∧ f (p 1) = q 1 ∧ f (p 2) = q 2) ∨
      (f (p 0) = q 0 ∧ f (p 1) = q 0) := normalize_spec f0 f1 f2
  apply exists_of_relabel v p q
  rcases hs with ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
  · apply distinct_favorites w hwn
    · intro g
      change v (p 0) (q g) ≤ v (p 0) (q 0)
      rw [← h0]
      exact hf (p 0) (q g)
    · intro g
      change v (p 1) (q g) ≤ v (p 1) (q 1)
      rw [← h1]
      exact hf (p 1) (q g)
    · intro g
      change v (p 2) (q g) ≤ v (p 2) (q 2)
      rw [← h2]
      exact hf (p 2) (q g)
  · apply shared_favorite_at_zero w hwn
    · intro g
      change v (p 0) (q g) ≤ v (p 0) (q 0)
      rw [← h0]
      exact hf (p 0) (q g)
    · intro g
      change v (p 1) (q g) ≤ v (p 1) (q 0)
      rw [← h1]
      exact hf (p 1) (q g)

end EFXThirdMethod.FiveGoods

/-!
# The complete distinct-favorites branch for three agents and eight goods

Append this section after `Foundation.lean` and `FiveGoods.lean`.
The five-good existence theorem is proved in this file's preceding section;
it is not an assumed hypothesis of the eight-good theorem below.
-/

namespace EFXThirdMethod.Foundation

variable {I G H : Type*} [DecidableEq G] [DecidableEq H]

theorem value_map (v : I → G → ℝ) (i : I) (e : H ↪ G) (S : Finset H) :
    value v i (S.map e) = value (fun i h => v i (e h)) i S := by
  simp [value]

theorem erase_map (e : H ↪ G) (S : Finset H) (g : H) :
    (S.map e).erase (e g) = (S.erase g).map e := by
  ext x
  constructor
  · intro hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    apply Finset.mem_map.mpr
    refine ⟨y, Finset.mem_erase.mpr ⟨?_, hy⟩, hyx⟩
    intro h
    subst y
    exact hne hyx.symm
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_map.mpr ⟨y, hy, hyx⟩⟩
    intro h
    exact hne (e.injective (hyx.trans h))

theorem literalEFX_map (v : I → G → ℝ) (e : H ↪ G) (X : I → Finset H)
    (he : LiteralEFX (fun i h => v i (e h)) X) :
    LiteralEFX v (fun i => (X i).map e) := by
  intro i j g hg
  obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hg
  rw [erase_map, value_map, value_map]
  exact he i j h hh

/-- The first exhaustive branch of `complete-3x8.md`, including its
five-tail existence proof: three distinct physical global favorites
imply a complete literal EFX allocation of all eight goods. -/
theorem three_agents_eight_goods_distinct_favorites
    (v : Fin 3 → Fin 8 → ℝ)
    (hn : Nonnegative v)
    (a : Fin 3 → Fin 8)
    (hinj : Function.Injective a)
    (hf : ∀ i, Favorite v i (a i)) :
    HasCompleteEFX v := by
  classical
  let A : Finset (Fin 8) := Finset.univ.image a
  let R : Finset (Fin 8) := Finset.univ \ A
  have hA : A.card = 3 := by
    dsimp [A]
    rw [Finset.card_image_of_injective _ hinj]
    decide
  have hR : R.card = 5 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), hA]
    decide
  have hRtype : Fintype.card ↥R = 5 := by
    simpa using hR
  let e : Fin 5 ≃ ↥R := (Fintype.equivFinOfCardEq hRtype).symm
  let emb : Fin 5 ↪ Fin 8 :=
    ⟨fun k => (e k).val, by
      intro k l h
      apply e.injective
      exact Subtype.ext h⟩
  let w : FiveGoods.Valuation := fun i g => v i (emb g)
  obtain ⟨X, hXcomplete, hXefx⟩ := FiveGoods.exists_complete_efx w
    (fun i g => hn i (emb g))
  let T : Fin 3 → Finset (Fin 8) := fun i => (X i).map emb
  have hnR (i : Fin 3) : a i ∉ R := by
    intro h
    have hnot := (Finset.mem_sdiff.mp h).2
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have havoid : ∀ i j, a i ∉ T j := by
    intro i j h
    obtain ⟨k, _hk, hka⟩ := Finset.mem_map.mp h
    have hmem : emb k ∈ R := (e k).property
    exact hnR i (hka ▸ hmem)
  have htail : ∀ g : Fin 8, (∀ i, g ≠ a i) → ∃! i, g ∈ T i := by
    intro g hg
    have hgR : g ∈ R := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ g, ?_⟩
      intro h
      obtain ⟨i, _hi, hig⟩ := Finset.mem_image.mp h
      exact hg i hig.symm
    let k : Fin 5 := e.symm ⟨g, hgR⟩
    have hkg : emb k = g := by
      change (e (e.symm ⟨g, hgR⟩)).val = g
      exact congrArg Subtype.val (e.apply_symm_apply ⟨g, hgR⟩)
    obtain ⟨i, hi, hu⟩ := hXcomplete k
    refine ⟨i, Finset.mem_map.mpr ⟨k, hi, hkg⟩, ?_⟩
    intro j hj
    obtain ⟨l, hl, hlg⟩ := Finset.mem_map.mp hj
    have hlk : l = k := emb.injective (hlg.trans hkg.symm)
    exact hu j (hlk ▸ hl)
  have hEFX : LiteralEFX v T :=
    literalEFX_map v emb X hXefx
  exact favorites_lift_complete_literalEFX v a T hn hf hinj havoid htail hEFX

end EFXThirdMethod.Foundation


/-!
# A concrete recut from folder 03

This file proves the final allocation repair in
`shared-favorite-detached-quartet-both-pure-heads-paid.md`.
It is a sufficient-case theorem, not the unrestricted three-agent theorem.

Physical labels: x = 0, y = 1, j = 2, V - j = {3,4},
the common pure pair P = {5,6}, and u = 7.
The allocation is A : x+j, B : P+u, C : y+(V-j).
All eight goods, including zero-valued goods, occur in the deletion tests.
-/

namespace EFXThirdMethod.DetachedQuartetRepair

abbrev Agent := Fin 3
abbrev Good := Fin 8
abbrev Valuation := Agent → Good → ℝ
abbrev Allocation := Agent → Finset Good

def value (v : Valuation) (i : Agent) (S : Finset Good) : ℝ :=
  ∑ g ∈ S, v i g

def Complete (X : Allocation) : Prop :=
  ∀ g : Good, ∃! i : Agent, g ∈ X i

/-- Literal EFX: the deleted good need not have positive value. -/
def LiteralEFX (v : Valuation) (X : Allocation) : Prop :=
  ∀ (i j : Agent) (g : Good), g ∈ X j →
    value v i ((X j).erase g) ≤ value v i (X i)

def favorite : Agent → Good := ![0, 0, 1]

def repairedAllocation : Allocation := ![{0, 2}, {5, 6, 7}, {1, 3, 4}]

theorem repairedAllocation_complete : Complete repairedAllocation := by
  unfold Complete ExistsUnique
  decide

/--
The concrete final recut is literally EFX under the inequalities established
in the corresponding last case of the manuscript. The hypotheses state
every numerical assumption used here, rather than assuming any existence
theorem about EFX allocations.
-/
theorem repairedAllocation_literalEFX
    (v : Valuation)
    (nonneg : ∀ (i : Agent) (g : Good), 0 ≤ v i g)
    (favorites : ∀ (i : Agent) (g : Good), v i g ≤ v i (favorite i))
    (paidA : v 0 3 + v 0 4 ≤ v 0 0)
    (paidB : v 1 3 + v 1 4 ≤ v 1 0)
    (greatestA3 : v 0 3 ≤ v 0 2)
    (greatestA4 : v 0 4 ≤ v 0 2)
    (pairAbovePadA : v 0 0 + v 0 7 < v 0 5 + v 0 6)
    (pairAboveAnchorB : v 1 0 + v 1 1 < v 1 5 + v 1 6)
    (pairBelowReceiptA : v 0 5 + v 0 6 < v 0 0 + v 0 2)
    (pairCheapC : v 2 5 + v 2 6 < v 2 0)
    (oldCutC : v 2 1 + v 2 5 + v 2 7 ≤ v 2 2 + v 2 3 + v 2 4) :
    LiteralEFX v repairedAllocation := by
  intro i j g hg
  have n0 := nonneg i 0
  have n1 := nonneg i 1
  have n2 := nonneg i 2
  have n3 := nonneg i 3
  have n4 := nonneg i 4
  have n5 := nonneg i 5
  have n6 := nonneg i 6
  have n7 := nonneg i 7
  have f0 := favorites i 0
  have f1 := favorites i 1
  have f2 := favorites i 2
  have f3 := favorites i 3
  have f4 := favorites i 4
  have f5 := favorites i 5
  have f6 := favorites i 6
  have f7 := favorites i 7
  clear nonneg favorites
  fin_cases i <;> fin_cases j <;> fin_cases g <;>
    norm_num [repairedAllocation, value, favorite] at * <;> linarith

theorem exists_complete_literalEFX_of_final_recut
    (v : Valuation)
    (nonneg : ∀ (i : Agent) (g : Good), 0 ≤ v i g)
    (favorites : ∀ (i : Agent) (g : Good), v i g ≤ v i (favorite i))
    (paidA : v 0 3 + v 0 4 ≤ v 0 0)
    (paidB : v 1 3 + v 1 4 ≤ v 1 0)
    (greatestA3 : v 0 3 ≤ v 0 2)
    (greatestA4 : v 0 4 ≤ v 0 2)
    (pairAbovePadA : v 0 0 + v 0 7 < v 0 5 + v 0 6)
    (pairAboveAnchorB : v 1 0 + v 1 1 < v 1 5 + v 1 6)
    (pairBelowReceiptA : v 0 5 + v 0 6 < v 0 0 + v 0 2)
    (pairCheapC : v 2 5 + v 2 6 < v 2 0)
    (oldCutC : v 2 1 + v 2 5 + v 2 7 ≤ v 2 2 + v 2 3 + v 2 4) :
    ∃ X : Allocation, Complete X ∧ LiteralEFX v X := by
  exact ⟨repairedAllocation, repairedAllocation_complete,
    repairedAllocation_literalEFX v nonneg favorites paidA paidB
      greatestA3 greatestA4 pairAbovePadA pairAboveAnchorB
      pairBelowReceiptA pairCheapC oldCutC⟩

end EFXThirdMethod.DetachedQuartetRepair

#print axioms EFXThirdMethod.FiveGoods.exists_complete_efx
#print axioms EFXThirdMethod.Foundation.three_agents_eight_goods_distinct_favorites
#print axioms EFXThirdMethod.Foundation.exists_nonempty_scalar_cut
#print axioms EFXThirdMethod.Foundation.common_favorite_same_side_triple
#print axioms EFXThirdMethod.DetachedQuartetRepair.exists_complete_literalEFX_of_final_recut

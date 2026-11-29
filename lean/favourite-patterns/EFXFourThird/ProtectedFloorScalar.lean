import EFXFourThird.LowerCapStrongBComplete

/-! A floor-constrained physical scalar cut with protected positions in
the original weak-B y/pure market. The exact literal head condition
certifies that a maximal smaller receipt never has an immovable veto. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

def ScalarKeepSeparate (f : Good) (M A B : Finset Good) : Prop :=
  (f ∈ A ∧ M ⊆ B) ∨ (f ∈ B ∧ M ⊆ A)

theorem ScalarKeepSeparate.swap {f : Good} {M A B : Finset Good}
    (h : ScalarKeepSeparate f M A B) : ScalarKeepSeparate f M B A := h.symm

theorem ScalarKeepSeparate.move {f a : Good} {M A B : Finset Good}
    (h : ScalarKeepSeparate f M A B) (hf : a ≠ f) (hm : a ∉ M) :
    ScalarKeepSeparate f M (insert a A) (B.erase a) := by
  rcases h with h | h
  · left
    exact ⟨Finset.mem_insert_of_mem h.1,fun t ht => Finset.mem_erase.mpr ⟨fun eq => hm (eq ▸ ht),h.2 ht⟩⟩
  · right
    exact ⟨Finset.mem_erase.mpr ⟨hf.symm,h.1⟩,h.2.trans (Finset.subset_insert _ _)⟩

set_option maxHeartbeats 3700000 in
theorem scalar_six_keep_physical_marks
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (f : Good) (S M : Finset Good)
    (ceil : ∀ a ∈ S, v i a ≤ v i f)
    (immovable : ∀ A B : Finset Good, ScalarStock S A B →
      2 ≤ A.card → 2 ≤ B.card → ScalarKeepSeparate f M A B →
      ∀ g ∈ B, (g = f ∨ g ∈ M) → value v i (B.erase g) ≤ v i f)
    (start : ∃ A B : Finset Good, ScalarStock S A B ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ ScalarKeepSeparate f M A B ∧
      v i f ≤ value v i A ∧ v i f ≤ value v i B) :
    ∃ A B : Finset Good, ScalarStock S A B ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ f ∈ A ∧ M ⊆ B ∧
      v i f ≤ value v i A ∧ v i f ≤ value v i B ∧ ScalarIsEFX v i A B := by
  classical
  let D := Finset Good × Finset Good
  let : Fintype D := Fintype.ofFinite D
  let admissible (P : D) : Prop :=
    ScalarStock S P.1 P.2 ∧ 2 ≤ P.1.card ∧ 2 ≤ P.2.card ∧
    ScalarKeepSeparate f M P.1 P.2 ∧ v i f ≤ value v i P.1 ∧ value v i P.1 ≤ value v i P.2
  let E := (Finset.univ : Finset D).filter admissible
  have test (P : D) : P ∈ E ↔ admissible P := by simp [E]
  have nz : E.Nonempty := by
    obtain ⟨A,B,s,ac,bc,k,af,bf⟩ := start
    rcases le_total (value v i A) (value v i B) with h | h
    · exact ⟨(A,B),(test _).mpr ⟨s,ac,bc,k,af,h⟩⟩
    · exact ⟨(B,A),(test _).mpr ⟨s.symm,bc,ac,k.swap,bf,h⟩⟩
  obtain ⟨P,hP,highest⟩ := Finset.exists_max_image E (fun P => value v i P.1) nz
  let E' := E.filter (fun Q : D => value v i Q.1 = value v i P.1)
  have nz' : E'.Nonempty := ⟨P,by simp [E',hP]⟩
  obtain ⟨Q,hQ,large⟩ := Finset.exists_max_image E' (fun P => P.1.card) nz'
  have qActual := Finset.mem_filter.mp hQ
  let A := Q.1
  let B := Q.2
  obtain ⟨real,ac,bc,keep,af,ab⟩ := (test Q).mp qActual.1
  have bf := af.trans ab
  have noB : ∀ g ∈ B, value v i (B.erase g) ≤ value v i A := by
    intro g hg
    by_contra! debt
    have movable : g ≠ f ∧ g ∉ M := by
      constructor
      · intro he
        exact not_lt_of_ge ((immovable A B real ac bc keep g hg (Or.inl he)).trans af) debt
      · intro he
        exact not_lt_of_ge ((immovable A B real ac bc keep g hg (Or.inr he)).trans af) debt
    have p : 2 ≤ (B.erase g).card := by
      by_contra nb
      have noHead : value v i (B.erase g) ≤ v i f := by
        have hc : (B.erase g).card ≤ 1 := by omega
        have cases : (B.erase g).card = 0 ∨ (B.erase g).card = 1 := by omega
        rcases cases with h | h
        · rw [Finset.card_eq_zero.mp h]
          simpa [value] using hn i f
        · obtain ⟨a,h⟩ := Finset.card_eq_one.mp h
          have ha : a ∈ B.erase g := by simp [h]
          simpa [value,h] using ceil a (real.right_subset (Finset.mem_of_mem_erase ha))
      exact not_lt_of_ge (noHead.trans af) debt
    let X := insert g A
    let Y := B.erase g
    have gs : g ∉ A := Finset.disjoint_left.mp real.disjoint.symm hg
    have new : ScalarStock S X Y := real.transfer hg
    have good : ScalarKeepSeparate f M X Y := keep.move movable.1 movable.2
    have xc : X.card = A.card + 1 := Finset.card_insert_of_notMem gs
    have xa : 2 ≤ X.card := by
      rw [xc]
      exact (show 2 ≤ A.card from ac).trans (Nat.le_succ _)
    have fx : value v i A ≤ value v i X := value_subset_monotone hn i (Finset.subset_insert _ _)
    rcases le_total (value v i X) (value v i Y) with e | e
    · have eP : (X,Y) ∈ E := (test _).mpr ⟨new,xa,p,good,af.trans fx,e⟩
      have vr : value v i X ≤ value v i A := (highest (X,Y) eP).trans (le_of_eq qActual.2.symm)
      have eq : value v i X = value v i A := le_antisymm vr fx
      have ex : (X,Y) ∈ E' := Finset.mem_filter.mpr ⟨eP,eq.trans qActual.2⟩
      have size : X.card ≤ A.card := large (X,Y) ex
      omega
    · have eP : (Y,X) ∈ E := (test _).mpr ⟨new.symm,p,xa,good.swap,af.trans debt.le,e⟩
      exact not_lt_of_ge ((highest (Y,X) eP).trans (le_of_eq qActual.2.symm)) debt
  have noA : ∀ g ∈ A, value v i (A.erase g) ≤ value v i B := fun g hg =>
    (value_erase_le v hn i A g hg).trans ab
  rcases keep with he | he
  · exact ⟨A,B,real,ac,bc,he.1,he.2,af,bf,noA,noB⟩
  · exact ⟨B,A,real.symm,bc,ac,he.1,he.2,bf,af,noB,noA⟩

end EFXFourThird

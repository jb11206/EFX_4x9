import EFXFourThird.MandatoryDStrongGaps

/-! Exact physical S/T omission market at the two remaining active
rows. The missing-cross case shares one actual greatest R label. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

def MandatoryS (v : Valuation) (i : Agent) (y z : Good) (R : Finset Good) (t : Good) : Prop :=
  ∀ r ∈ R.erase t, v i z + v i r ≤ v i y + v i t

def MandatoryT (v : Valuation) (i : Agent) (y z : Good) (R : Finset Good) (t : Good) : Prop :=
  v i y ≤ v i z + value v i (R.erase t)

set_option maxHeartbeats 2600000 in
theorem mandatory_omission_market
    {v : Valuation} {y z : Good} (hn : Nonnegative v)
    (yb : v 1 z ≤ v 1 y) (yc : v 2 z ≤ v 2 y)
    (R : Finset Good) (rn : R.Nonempty) :
    (∃ t ∈ R, (MandatoryS v 1 y z R t ∧ MandatoryT v 2 y z R t) ∨
      (MandatoryS v 2 y z R t ∧ MandatoryT v 1 y z R t)) ∨
    ((∀ t ∈ R, ¬ MandatoryT v 1 y z R t) ∧ (∀ t ∈ R, ¬ MandatoryT v 2 y z R t)) ∨
    ∃ r ∈ R, ∀ t ∈ R.erase r, v 1 y + v 1 t < v 1 z + v 1 r ∧
      v 2 y + v 2 t < v 2 z + v 2 r := by
  by_cases cross : ∃ t ∈ R, (MandatoryS v 1 y z R t ∧ MandatoryT v 2 y z R t) ∨
      (MandatoryS v 2 y z R t ∧ MandatoryT v 1 y z R t)
  · exact Or.inl cross
  right
  have failB (t : Good) (ht : t ∈ R) (s : MandatoryS v 1 y z R t) :
      ¬ MandatoryT v 2 y z R t := fun h => cross ⟨t,ht,Or.inl ⟨s,h⟩⟩
  have failC (t : Good) (ht : t ∈ R) (s : MandatoryS v 2 y z R t) :
      ¬ MandatoryT v 1 y z R t := fun h => cross ⟨t,ht,Or.inr ⟨s,h⟩⟩
  have unT (i : Agent) (t : Good) (h : ¬ MandatoryT v i y z R t) : MandatoryS v i y z R t := by
    intro r hr
    have hd := atom_le_whole_of_member hn i (R.erase t) hr
    have he : v i z + value v i (R.erase t) < v i y := lt_of_not_ge h
    linarith [hn i t]
  by_cases bAny : ∃ t ∈ R, MandatoryT v 1 y z R t
  swap
  · left
    have bt (t : Good) (ht : t ∈ R) : ¬ MandatoryT v 1 y z R t :=
      fun hh => bAny ⟨t,ht,hh⟩
    exact ⟨bt,fun t ht => failB t ht (unT 1 t (bt t ht))⟩
  by_cases cAny : ∃ t ∈ R, MandatoryT v 2 y z R t
  swap
  · left
    have ct (t : Good) (ht : t ∈ R) : ¬ MandatoryT v 2 y z R t :=
      fun hh => cAny ⟨t,ht,hh⟩
    exact ⟨fun t ht => failC t ht (unT 2 t (ct t ht)),ct⟩
  right
  obtain ⟨rb,rbm,bmax⟩ := Finset.exists_max_image R (v 1) rn
  obtain ⟨rc,rcm,cmax⟩ := Finset.exists_max_image R (v 2) rn
  have sb : MandatoryS v 1 y z R rb := fun g hg =>
    add_le_add yb (bmax g (Finset.mem_of_mem_erase hg))
  have sc : MandatoryS v 2 y z R rc := fun g hg =>
    add_le_add yc (cmax g (Finset.mem_of_mem_erase hg))
  have fb : v 1 y < v 1 z + v 1 rb := by
    by_contra! h
    obtain ⟨t,ht,cPay⟩ := cAny
    apply failB t ht _ cPay
    intro g hg
    exact (add_le_add le_rfl (bmax g (Finset.mem_of_mem_erase hg))).trans
      (h.trans (le_add_of_nonneg_right (hn 1 t)))
  have fc : v 2 y < v 2 z + v 2 rc := by
    by_contra! h
    obtain ⟨t,ht,bPay⟩ := bAny
    apply failC t ht _ bPay
    intro g hg
    exact (add_le_add le_rfl (cmax g (Finset.mem_of_mem_erase hg))).trans
      (h.trans (le_add_of_nonneg_right (hn 2 t)))
  have tb (t : Good) (ht : t ≠ rb) : MandatoryT v 1 y z R t :=
    fb.le.trans (add_le_add le_rfl (atom_le_whole_of_member hn 1 (R.erase t) (Finset.mem_erase.mpr ⟨ht.symm,rbm⟩)))
  have tc (t : Good) (ht : t ≠ rc) : MandatoryT v 2 y z R t :=
    fc.le.trans (add_le_add le_rfl (atom_le_whole_of_member hn 2 (R.erase t) (Finset.mem_erase.mpr ⟨ht.symm,rcm⟩)))
  have common : rb = rc := by
    by_contra hh
    exact failB rb rbm sb (tc rb hh)
  subst rc
  refine ⟨rb,rbm,?_⟩
  intro t ht
  have tn := (Finset.mem_erase.mp ht).1
  have tr := Finset.mem_of_mem_erase ht
  have nsb : ¬ MandatoryS v 1 y z R t := fun h => failB t tr h (tc t tn)
  have nsc : ¬ MandatoryS v 2 y z R t := fun h => failC t tr h (tb t tn)
  constructor
  · simp only [MandatoryS,not_forall] at nsb
    obtain ⟨g,hh,ng⟩ := nsb
    have hg : v 1 y + v 1 t < v 1 z + v 1 g := lt_of_not_ge ng
    exact hg.trans_le (add_le_add le_rfl (bmax g (Finset.mem_of_mem_erase hh)))
  · simp only [MandatoryS,not_forall] at nsc
    obtain ⟨g,hh,ng⟩ := nsc
    have hg : v 2 y + v 2 t < v 2 z + v 2 g := lt_of_not_ge ng
    exact hg.trans_le (add_le_add le_rfl (cmax g (Finset.mem_of_mem_erase hh)))

end EFXFourThird

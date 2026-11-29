import EFXFourThird.LowerCapStrongBLegalPads

/-! With the native second and third legal omissions both still in the
low-five residue, all three omit-one price ceilings align below z. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1800000 in
theorem lower_cap_three_mandatory_below_z
    {v : Valuation} {x y z q m n : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (hm : m ∈ (threeTails x y z).erase q)
    (hn : n ∈ ((threeTails x y z).erase q).erase m)
    (hq : LowerCapLowFive v x y z q)
    (rm : LowerCapLowFive v x y z m)
    (rn : LowerCapLowFive v x y z n) :
    ∀ (i : Agent) (T : Finset Good), T ⊆ threeTails x y z →
      (q ∉ T ∨ m ∉ T ∨ n ∉ T) → value v i T < v i z := by
  let L := threeTails x y z
  let Q := L.erase q
  let M := L.erase m
  let N := L.erase n
  have mL := Finset.mem_of_mem_erase hm
  have nL := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)
  have qm := (Finset.mem_erase.mp hm).1.symm
  have qn := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hn)).1.symm
  have mn := (Finset.mem_erase.mp hn).1.symm
  have qM : q ∈ M := Finset.mem_erase.mpr ⟨qm,qL⟩
  have nM : n ∈ M := Finset.mem_erase.mpr ⟨mn.symm,nL⟩
  have mN : m ∈ N := Finset.mem_erase.mpr ⟨mn,mL⟩
  have three (i : Agent)
      (fq : value v i Q < max (v i z) (v i q))
      (fm : value v i M < max (v i z) (v i m))
      (fn : value v i N < max (v i z) (v i n)) :
      value v i Q < v i z ∧ value v i M < v i z ∧ value v i N < v i z := by
    have hmEq : value v i L = v i m + value v i M := value_erase v i m L mL
    have hnEq : value v i L = v i n + value v i N := value_erase v i n L nL
    have others : value v i M < v i z ∧ value v i N < v i z := by
      by_cases mLow : v i m ≤ v i n
      · have mnM := mLow.trans (atom_le_whole_of_member ctx.nonnegative i M nM)
        have mz : value v i M < v i z :=
          (lt_max_iff.mp fm).resolve_right (not_lt_of_ge mnM)
        exact ⟨mz,by linarith⟩
      · have nmN := (le_of_lt (lt_of_not_ge mLow)).trans
          (atom_le_whole_of_member ctx.nonnegative i N mN)
        have nz : value v i N < v i z :=
          (lt_max_iff.mp fn).resolve_right (not_lt_of_ge nmN)
        exact ⟨by linarith,nz⟩
    have qz := (atom_le_whole_of_member ctx.nonnegative i M qM).trans_lt others.1
    exact ⟨by rwa [max_eq_left qz.le] at fq,others⟩
  have all (i : Agent) : value v i Q < v i z ∧ value v i M < v i z ∧ value v i N < v i z := by
    change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) at hq rm rn
    obtain ⟨_,_,q0,q1,q2,q3⟩ := hq
    obtain ⟨_,_,m0,m1,m2,m3⟩ := rm
    obtain ⟨_,_,n0,n1,n2,n3⟩ := rn
    fin_cases i
    · exact three 0 q0 m0 n0
    · exact three 1 q1 m1 n1
    · exact three 2 q2 m2 n2
    · exact ⟨q3,m3,n3⟩
  intro i T tL avoid
  rcases avoid with notQ | notM | notN
  · have sub : T ⊆ Q := fun g hg => Finset.mem_erase.mpr ⟨fun e => notQ (e ▸ hg),tL hg⟩
    exact (value_subset_monotone ctx.nonnegative i sub).trans_lt (all i).1
  · have sub : T ⊆ M := fun g hg => Finset.mem_erase.mpr ⟨fun e => notM (e ▸ hg),tL hg⟩
    exact (value_subset_monotone ctx.nonnegative i sub).trans_lt (all i).2.1
  · have sub : T ⊆ N := fun g hg => Finset.mem_erase.mpr ⟨fun e => notN (e ▸ hg),tL hg⟩
    exact (value_subset_monotone ctx.nonnegative i sub).trans_lt (all i).2.2

end EFXFourThird

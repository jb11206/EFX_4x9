import EFXFourThird.ShiftedHallGreatestPStrongGuard
import EFXFourThird.PaddedNativeAWideSpend

/-! Physical high-s D-refusal stock: x, the actual paid U, y+h,
and z+p+k, with (h,k) either order of the two distinct s,d labels. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private theorem complete_under_physical_good_permutation
    {X Y : Agent → Finset Good} (h : Complete X) (e : Equiv.Perm Good)
    (eq : ∀ i, Y i = (X i).image e) : Complete Y := by
  intro g
  obtain ⟨i,hi,uniq⟩ := h (e.symm g)
  refine ⟨i,by change g ∈ Y i; rw [eq]; exact Finset.mem_image.mpr ⟨e.symm g,hi,e.apply_symm_apply g⟩,?_⟩
  intro j hj
  change g ∈ Y j at hj
  rw [eq] at hj
  obtain ⟨a,ha,hag⟩ := Finset.mem_image.mp hj
  have he : a = e.symm g := by apply e.injective; rw [e.apply_symm_apply]; exact hag
  exact uniq j (he ▸ ha)

private theorem shifted_hall_high_D_swap_goods
    {x y z p s d : Good} {U : Finset Good}
    (old : Complete (![{x},{y,s},U,insert d ({z,p} : Finset Good)] : Agent → Finset Good))
    (sx : s ≠ x) (sy : s ≠ y) (sz : s ≠ z) (sp : s ≠ p)
    (dx : d ≠ x) (dy : d ≠ y) (dz : d ≠ z) (dp : d ≠ p)
    (sd : s ≠ d) (sU : s ∉ U) (dU : d ∉ U) :
    Complete (![{x},{y,d},U,insert s ({z,p} : Finset Good)] : Agent → Finset Good) := by
  let e := Equiv.swap s d
  have keep (t : Good) (ts : t ≠ s) (td : t ≠ d) : e t = t :=
    Equiv.swap_apply_of_ne_of_ne ts td
  have sTo : e s = d := Equiv.swap_apply_left _ _
  have dTo : e d = s := Equiv.swap_apply_right _ _
  have uTo : U.image e = U := by
    ext t
    constructor
    · intro hm
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
      have hkeep := keep a (fun eq => sU (eq ▸ ha)) (fun eq => dU (eq ▸ ha))
      rw [hkeep] at he
      exact he ▸ ha
    · intro ht
      exact Finset.mem_image.mpr ⟨t,ht,keep t (fun eq => sU (eq ▸ ht)) (fun eq => dU (eq ▸ ht))⟩
  refine complete_under_physical_good_permutation old e ?_
  intro i
  fin_cases i
  · change ({x} : Finset Good) = ({x} : Finset Good).image e
    rw [Finset.image_singleton,keep x sx.symm dx.symm]
  · change ({y,d} : Finset Good) = ({y,s} : Finset Good).image e
    rw [Finset.image_insert,Finset.image_singleton,keep y sy.symm dy.symm,sTo]
  · exact uTo.symm
  · change insert s ({z,p} : Finset Good) = (insert d ({z,p} : Finset Good)).image e
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,dTo,
      keep z sz.symm dz.symm,keep p sp.symm dp.symm]

set_option maxHeartbeats 1800000 in
theorem shifted_hall_high_D_trial_stock
    {v : Valuation} {x y z p q r s d hmark kmark : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (nat : ShiftedHallHighDRefusal v x y z p q r s d)
    (order : (hmark = s ∧ kmark = d) ∨ (hmark = d ∧ kmark = s)) :
    let U := (insert r (insert q (shiftedHallPair x y z p q r s))).erase d
    Complete (![{x},{y,hmark},U,insert kmark ({z,p} : Finset Good)] : Agent → Finset Good) := by
  dsimp
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let W := insert r (insert q P)
  let U := W.erase d
  let T := shiftedHallTails x y z p q
  have pL := Finset.mem_of_mem_erase h.p_mem
  obtain ⟨hs,wc,wL⟩ := shifted_hall_p_high_quartet_stock ctx h bad
  have first := padded_native_mount_inventory ctx.xy ctx.xz ctx.yz pL hs.symm nat.d_mem
  -- The mount lemma puts the peeled pure side at B. Swap B and C.
  let E : Equiv.Perm Agent := Equiv.swap (1 : Agent) 2
  have base : Complete (![{x},{y,s},U,insert d ({z,p} : Finset Good)] : Agent → Finset Good) := by
    intro t
    obtain ⟨i,hi,hu⟩ := first t
    let X : Agent → Finset Good := ![{x},U,{y,s},insert d ({z,p} : Finset Good)]
    let Y : Agent → Finset Good := ![{x},{y,s},U,insert d ({z,p} : Finset Good)]
    have ee (j : Agent) : Y j = X (E j) := by fin_cases j <;> rfl
    refine ⟨E.symm i,by change t ∈ Y (E.symm i); rw [ee,E.apply_symm_apply]; exact hi,?_⟩
    intro j hj
    apply E.injective
    rw [E.apply_symm_apply]
    change t ∈ Y j at hj
    rw [ee] at hj
    exact hu (E j) hj
  rcases order with ⟨hh,kk⟩ | ⟨hh,kk⟩
  · rw [hh,kk]; exact base
  · rw [hh,kk]
    have sT : s ∈ T := Finset.mem_of_mem_erase bad.s_mem
    have Ts : T ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    obtain ⟨sx,sy,sz⟩ := threeTails_avoids (Ts sT)
    obtain ⟨dx,dy,dz⟩ := threeTails_avoids (wL nat.d_mem)
    have sp : s ≠ p := (Finset.mem_erase.mp sT).1
    have dp : d ≠ p := by
      have c := hs.right_subset nat.d_mem
      have dy' := (Finset.mem_insert.mp c).resolve_left dy
      exact (Finset.mem_erase.mp dy').1
    have sW : s ∉ W := Finset.disjoint_left.mp hs.disjoint (by simp)
    have sd : s ≠ d := fun eq => sW (eq.symm ▸ nat.d_mem)
    exact shifted_hall_high_D_swap_goods base sx sy sz sp dx dy dz dp sd
      (fun hm => sW (Finset.mem_of_mem_erase hm)) (Finset.notMem_erase _ _)

end EFXFourThird

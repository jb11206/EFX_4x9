import Pro22TwoClans.ScalarThreeOneSoleUnpaidSetup
import Pro22TwoClans.ScalarTwoTwoMarkets

/-! The physical F+spare repair for two disjoint strict right-row
desires.  G remains bare; a padded F is exposed only with its explicit
native-price funding.  UNCHECKED pending pinned replay. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}

theorem DisjointThreeOneContext.complete_right_double_market
    (h : DisjointThreeOneContext w B base low lower X)
    (u v : Agent) (hu : u = 1 ∨ u = 2) (hv : v = 1 ∨ v = 2) (huv : u ≠ v)
    (K L : Finset (Fin 5)) (n : Fin 5) (hKL : Disjoint K L)
    (hnK : n ∉ K) (hnL : n ∉ L) (hcard : K.card + L.card = 4)
    (hC : ∀ i, i = 1 ∨ i = 2 → HeadBound w i (packet base low 0 K) (w i (base 2)))
    (hD : ∀ i, i = 1 ∨ i = 2 → HeadBound w i (packet base low 1 L) (w i (base 2)))
    (hCS : HeadBound w 0 (packet base low 0 K) (w 0 (base 3)))
    (hDS : HeadBound w 0 (packet base low 1 L) (w 0 (base 3)))
    (hCu : w u (base 2) ≤ price w base low u 0 K)
    (hDv : w v (base 2) ≤ price w base low v 1 L) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let P := packet base low 0 K
  let Q := packet base low 1 L
  let R := packet base low 2 {n}
  let e : Agent → Agent := ![0,3,2,1]
  let pads : Agent → Finset (Fin 5) := ![K,∅,{n},L]
  have he : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (pads i) (pads j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pads]
    all_goals exact hKL.symm
  have hc : (∑ i : Agent, (pads i).card) = 5 := by
    simp [pads,Fin.sum_univ_four]
    omega
  have heq : scalarLayoutBy base low e pads =
      (![P,{base 3},R,Q] : Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [scalarLayoutBy,e,pads,P,Q,R,packet]
  have hcomplete : Complete (![P,{base 3},R,Q] : Agent → Finset Good) := by
    rw [← heq]
    exact h.old.inventory.layoutBy_complete e he pads hd hc
  have hcores : oneCore B (![P,{base 3},R,Q] : Agent → Finset Good) := by
    rw [← heq]
    exact (h.old.inventory.layoutBy e he pads hd).cores
  let s : Equiv.Perm Agent := Equiv.ofBijective (![u,0,3,v] : Agent → Agent) (by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    all_goals first | exact False.elim (huv rfl) | decide)
  let w' : Valuation := fun i g => w (s i) g
  apply unpermute_complete_scalar s
  apply paired_spend_complete w' (fun i g => h.old.nonnegative (s i) g) B
    P Q R (base 3) (fun i => w' i (base 2)) hcomplete hcores
  · intro i
    exact packet_one_head h.old.inventory w h.old.nonnegative h.old.premium (s i) 2 n _ le_rfl
  · intro i
    change w (s i) (base 2) ≤ value w (s i) (packet base low 2 {n})
    rw [packet_value h.old.inventory]
    simp [price]
    linarith [h.old.nonnegative (s i) (low n)]
  · simpa [w',s,P,HeadBound,value] using hC u hu
  · simpa [w',s,Q,HeadBound,value] using hD u hu
  · simpa [w',s,P,HeadBound,value] using hC v hv
  · simpa [w',s,Q,HeadBound,value] using hD v hv
  · simpa [w',s,P,HeadBound,value] using hCS
  · simpa [w',s,Q,HeadBound,value] using hDS
  · simpa [w',s] using h.S_buys_F.trans h.S_gain.le
  · simpa [w',s,P,packet_value h.old.inventory,price] using hCu
  · simpa [w',s,Q,packet_value h.old.inventory,price] using hDv

variable {r : Agent} (h : SoleUnpaidContext w B base low lower X r)

include h

theorem SoleUnpaidContext.right_old_le_F (i : Agent) (hi : i = 1 ∨ i = 2) :
    value w i (X i) ≤ w i (base 2) := by
  rcases hi with rfl | rfl
  · exact h.nohard.disjoint.T_gain.le
  · simp [h.old.old_price,threeOneTails,price]

/-- A C+v+a / D+t+m switch, with the third actual original n on F. -/
theorem SoleUnpaidContext.finish_double_switch
    (a m n : Fin 5) (hperm : ({a,m,n} : Finset (Fin 5)) = {0,1,2})
    (hm : m = 1 ∨ m = 2)
    (u v : Agent) (hu : u = 1 ∨ u = 2) (hv : v = 1 ∨ v = 2) (huv : u ≠ v)
    (hC : w u (base 2) < price w base low u 0 {4,a})
    (hD : w v (base 2) < price w base low v 1 {3,m}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have haA : a ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hperm]; simp
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hm3 : m ≠ 3 := by rcases hm with rfl | rfl <;> decide
  have hChead : OldPaidHeads w X (packet base low 0 {4,a}) :=
    h.old.C_first_heads h.nohard.free_paid a haA
  have hDhead : OldPaidHeads w X (packet base low 1 {3,m}) :=
    h.D_double_heads 3 m (by decide) (by rcases hm with rfl | rfl <;> decide) hm3.symm
  have hmA : m ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hperm]; simp
  have hnA : n ∈ ({0,1,2} : Finset (Fin 5)) := by rw [← hperm]; simp
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have hm4 : m ≠ 4 := by fin_cases m <;> simp_all
  have hn3 : n ≠ 3 := by fin_cases n <;> simp_all
  have hn4 : n ≠ 4 := by fin_cases n <;> simp_all
  have hc : ({a,m,n} : Finset (Fin 5)).card = 3 := by rw [hperm]; decide
  have hpair (x y : Fin 5) : ({x,y} : Finset (Fin 5)).card ≤ 2 := by
    by_cases hxy : x = y <;> simp [hxy]
  have ham : a ≠ m := by
    intro he
    have hh : ({a,m,n} : Finset (Fin 5)) = {m,n} := by ext g; simp [he]
    rw [hh] at hc
    have hle := hpair m n
    omega
  have han : a ≠ n := by
    intro he
    have hh : ({a,m,n} : Finset (Fin 5)) = {n,m} := by ext g; simp [he,or_comm,or_assoc]
    rw [hh] at hc
    have hle := hpair n m
    omega
  have hmn : m ≠ n := by
    intro he
    have hh : ({a,m,n} : Finset (Fin 5)) = {a,n} := by ext g; simp [he]
    rw [hh] at hc
    have hle := hpair a n
    omega
  apply h.nohard.disjoint.complete_right_double_market u v hu hv huv {4,a} {3,m} n
    (by simp [Finset.disjoint_left,ha3,ha3.symm,hm4,hm4.symm,ham,ham.symm])
    (by simp [hn4,han.symm])
    (by simp [hn3,hmn.symm])
    (by simp [ha4,ha4.symm,hm3,hm3.symm])
  · intro i hi
    exact head_mono (hChead i) (h.right_old_le_F i hi)
  · intro i hi
    exact head_mono (hDhead i) (h.right_old_le_F i hi)
  · exact head_mono (hChead 0) h.nohard.disjoint.S_gain.le
  · exact head_mono (hDhead 0) h.nohard.disjoint.S_gain.le
  · exact hC.le
  · exact hD.le

theorem SoleUnpaidContext.swap_other_originals :
    SoleUnpaidContext w B base (fun a => low (Equiv.swap 1 2 a)) lower X r := by
  let e : Equiv.Perm (Fin 5) := Equiv.swap 1 2
  change SoleUnpaidContext w B base (fun a => low (e a)) lower X r
  have he0 : e 0 = 0 := by decide
  have he1 : e 1 = 2 := by decide
  have he2 : e 2 = 1 := by decide
  have he3 : e 3 = 3 := by decide
  have he4 : e 4 = 4 := by decide
  have hn : NoHardThreeOneContext w B base (fun a => low (e a)) lower X :=
    ⟨⟨h.old.permute_originals e (by decide) (by decide),h.nohard.disjoint.graph⟩,
      fun i => by simpa [price,he4] using h.nohard.free_paid i⟩
  refine ⟨hn,h.right,?_,?_,?_,?_⟩
  · simpa [he4,price] using h.S_veto
  · simpa [he3,price] using h.J_plain
  · simpa [he0,he4,price] using h.first
  · intro a ha
    have heA : e a ∈ ({0,1,2} : Finset (Fin 5)) := by fin_cases a <;> simp_all [he0,he1,he2,he3,he4]
    simpa only [he0] using h.native (e a) heA

end

end Pro22TwoClans

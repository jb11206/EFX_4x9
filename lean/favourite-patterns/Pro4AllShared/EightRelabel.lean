import Pro4AllShared.EightMaximum
import EFXFourThird.RoleNormal

/-!
# Bijection transport for physical local states

The labels used in the cash chapters are names for the original physical
goods. This module transports their valuations and inventories through
bijections; it never reselects a second favourite in a changed tie order.
All four maximality objectives, including deficient physical width, are
invariant under this transport.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def relabelValuation (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) : Valuation := fun i g => v (ρ i) (γ g)

def relabelAllocation (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (X : Agent → Finset Good) : Agent → Finset Good :=
  fun i => (X (ρ i)).image γ.symm

theorem mem_image_symm_iff {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (S : Finset α) (a : α) :
    a ∈ S.image σ.symm ↔ σ a ∈ S := by
  constructor
  · intro ha
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp ha
    have hEq : b = σ a := by simpa using congrArg σ hba
    simpa [← hEq] using hb
  · intro ha
    exact Finset.mem_image.mpr ⟨σ a,ha,by simp⟩

theorem image_symm_erase (γ : Equiv.Perm Good) (S : Finset Good) (g : Good) :
    (S.image γ.symm).erase g = (S.erase (γ g)).image γ.symm := by
  ext a
  rw [Finset.mem_erase,mem_image_symm_iff,mem_image_symm_iff,Finset.mem_erase]
  constructor
  · rintro ⟨hne,hm⟩
    exact ⟨fun h => hne (γ.injective h),hm⟩
  · rintro ⟨hne,hm⟩
    exact ⟨fun h => hne (congrArg γ h),hm⟩

theorem value_relabel_bundle (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (i : Agent) (S : Finset Good) :
    value (relabelValuation ρ γ v) i (S.image γ.symm) = value v (ρ i) S := by
  unfold value
  rw [Finset.sum_image γ.symm.injective.injOn]
  simp [relabelValuation]

theorem value_relabel_receipt (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) (i : Agent) :
    value (relabelValuation ρ γ v) i (relabelAllocation ρ γ X i) =
      value v (ρ i) (X (ρ i)) :=
  value_relabel_bundle ρ γ v i (X (ρ i))

theorem card_relabel_receipt (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (X : Agent → Finset Good) (i : Agent) :
    (relabelAllocation ρ γ X i).card = (X (ρ i)).card := by
  exact Finset.card_image_of_injective _ γ.symm.injective

@[simp] theorem relabelValuation_inverse (ρ : Equiv.Perm Agent)
    (γ : Equiv.Perm Good) (v : Valuation) :
    relabelValuation ρ.symm γ.symm (relabelValuation ρ γ v) = v := by
  funext i g
  simp [relabelValuation]

@[simp] theorem relabelAllocation_inverse (ρ : Equiv.Perm Agent)
    (γ : Equiv.Perm Good) (X : Agent → Finset Good) :
    relabelAllocation ρ.symm γ.symm (relabelAllocation ρ γ X) = X := by
  funext i
  ext g
  change g ∈ ((X (ρ (ρ.symm i))).image γ.symm).image (γ.symm).symm ↔ g ∈ X i
  rw [mem_image_symm_iff γ.symm, mem_image_symm_iff γ]
  simp

theorem relabel_nonnegative (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    {v : Valuation} (hn : Nonnegative v) : Nonnegative (relabelValuation ρ γ v) :=
  fun i g => hn (ρ i) (γ g)

theorem relabel_common_favorite (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    {v : Valuation} {e : Good} (he : ∀ i, Favorite v i e) :
    ∀ i, Favorite (relabelValuation ρ γ v) i (γ.symm e) := by
  intro i g
  simpa [relabelValuation] using he (ρ i) (γ g)

theorem relabel_local_floor (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    (hf : IsLocalFloor v e f) :
    IsLocalFloor (relabelValuation ρ γ v) (γ.symm e) (fun i => f (ρ i)) := by
  intro i
  constructor
  · obtain ⟨p,hpe,hp⟩ := (hf (ρ i)).1
    exact ⟨γ.symm p,fun h => hpe (γ.symm.injective h),by
      simpa [relabelValuation] using hp⟩
  · intro g hge
    have hg : γ g ≠ e := by
      intro h
      exact hge (by simpa using congrArg γ.symm h)
    exact (hf (ρ i)).2 (γ g) hg

theorem PartialInventory.relabel
    {X : Agent → Finset Good} {F : Finset Good}
    (inv : PartialInventory X F) (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good) :
    PartialInventory (relabelAllocation ρ γ X) (F.image γ.symm) := by
  constructor
  · intro g hg i hgi
    exact inv.free (γ g) ((mem_image_symm_iff γ F g).mp hg) (ρ i)
      ((mem_image_symm_iff γ (X (ρ i)) g).mp hgi)
  · intro g hg
    have hgf : γ g ∉ F := by
      intro h
      exact hg ((mem_image_symm_iff γ F g).mpr h)
    obtain ⟨i,hi,hu⟩ := inv.owned (γ g) hgf
    refine ⟨ρ.symm i,?_,?_⟩
    · apply (mem_image_symm_iff γ (X (ρ (ρ.symm i))) g).mpr
      simpa using hi
    · intro j hj
      have hj' : γ g ∈ X (ρ j) := (mem_image_symm_iff γ (X (ρ j)) g).mp hj
      apply ρ.injective
      simpa using hu (ρ j) hj'

theorem relabel_literalEFX (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    {v : Valuation} {X : Agent → Finset Good} (h : LiteralEFX v X) :
    LiteralEFX (relabelValuation ρ γ v) (relabelAllocation ρ γ X) := by
  intro i j g hg
  have hg' : γ g ∈ X (ρ j) := (mem_image_symm_iff γ (X (ρ j)) g).mp hg
  have hp := h (ρ i) (ρ j) (γ g) hg'
  change value (relabelValuation ρ γ v) i
      (((X (ρ j)).image γ.symm).erase g) ≤
    value (relabelValuation ρ γ v) i ((X (ρ i)).image γ.symm)
  rw [image_symm_erase,value_relabel_bundle,value_relabel_bundle]
  exact hp

theorem relabel_complete (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    {X : Agent → Finset Good} (h : Complete X) :
    Complete (relabelAllocation ρ γ X) := by
  intro g
  obtain ⟨i,hi,hu⟩ := h (γ g)
  refine ⟨ρ.symm i,?_,?_⟩
  · apply (mem_image_symm_iff γ (X (ρ (ρ.symm i))) g).mpr
    simpa using hi
  · intro j hj
    apply ρ.injective
    simpa using hu (ρ j) ((mem_image_symm_iff γ (X (ρ j)) g).mp hj)

theorem unrelabel_complete_efx (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    {v : Valuation} (h : HasCompleteEFX (relabelValuation ρ γ v)) :
    HasCompleteEFX v := by
  obtain ⟨Y,hc,he⟩ := h
  refine ⟨relabelAllocation ρ.symm γ.symm Y,
    relabel_complete ρ.symm γ.symm hc,?_⟩
  simpa using relabel_literalEFX ρ.symm γ.symm he

theorem LocalEight.relabel
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (h : LocalEight v e f X r t x)
    (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good) :
    LocalEight (relabelValuation ρ γ v) (γ.symm e) (fun i => f (ρ i))
      (relabelAllocation ρ γ X) (ρ.symm r) (ρ.symm t) (γ.symm x) := by
  constructor
  · simpa using h.inventory.relabel ρ γ
  · simp [relabelAllocation,h.bare]
  · exact fun heq => h.triple_ne (ρ.symm.injective heq)
  · intro i hir
    have hir' : ρ i ≠ r := by
      intro hEq
      exact hir (by simpa using congrArg ρ.symm hEq)
    rw [card_relabel_receipt,h.sizes (ρ i) hir']
    by_cases hit : i = ρ.symm t
    · subst i
      simp
    · have hit' : ρ i ≠ t := by
        intro hEq
        exact hit (by simpa using congrArg ρ.symm hEq)
      simp [hit,hit']
  · intro i
    rw [value_relabel_receipt]
    exact h.floor (ρ i)
  · exact relabel_literalEFX ρ γ h.efx

theorem relabel_fundedRows (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (e : Good) (X : Agent → Finset Good) :
    fundedRows (relabelValuation ρ γ v) (γ.symm e) (relabelAllocation ρ γ X) =
      (fundedRows v e X).image ρ.symm := by
  ext i
  rw [mem_image_symm_iff]
  simp only [fundedRows,Finset.mem_filter,Finset.mem_univ,true_and,
    value_relabel_receipt,relabelValuation,Equiv.apply_symm_apply]

theorem relabel_fundedCount (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (e : Good) (X : Agent → Finset Good) :
    fundedCount (relabelValuation ρ γ v) (γ.symm e) (relabelAllocation ρ γ X) =
      fundedCount v e X := by
  unfold fundedCount
  rw [relabel_fundedRows,Finset.card_image_of_injective _ ρ.symm.injective]

theorem relabel_clippedTotal (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (e : Good) (X : Agent → Finset Good) :
    clippedTotal (relabelValuation ρ γ v) (γ.symm e) (relabelAllocation ρ γ X) =
      clippedTotal v e X := by
  unfold clippedTotal
  simp_rw [value_relabel_receipt]
  simpa only [relabelValuation,Equiv.apply_symm_apply] using
    (Equiv.sum_comp ρ (fun i => min (value v i (X i)) (v i e)))

theorem relabel_deficientWidth (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (e : Good) (X : Agent → Finset Good) :
    deficientWidth (relabelValuation ρ γ v) (γ.symm e) (relabelAllocation ρ γ X) =
      deficientWidth v e X := by
  classical
  unfold deficientWidth
  simp_rw [value_relabel_receipt,card_relabel_receipt]
  simpa only [relabelValuation,Equiv.apply_symm_apply] using
    (Equiv.sum_comp ρ (fun i => if value v i (X i) < v i e then (X i).card else 0))

theorem relabel_totalReceipt (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) :
    totalReceipt (relabelValuation ρ γ v) (relabelAllocation ρ γ X) =
      totalReceipt v X := by
  unfold totalReceipt
  simp_rw [value_relabel_receipt]
  exact Equiv.sum_comp ρ (fun i => value v i (X i))

theorem EightMaximum.relabel
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x)
    (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good) :
    EightMaximum (relabelValuation ρ γ v) (γ.symm e) (fun i => f (ρ i))
      (relabelAllocation ρ γ X) (ρ.symm r) (ρ.symm t) (γ.symm x) := by
  classical
  let w := relabelValuation ρ γ v
  have pull {Y : Agent → Finset Good} {s u : Agent} {y : Good}
      (hY : LocalEight w (γ.symm e) (fun i => f (ρ i)) Y s u y) :
      LocalEight v e f (relabelAllocation ρ.symm γ.symm Y) (ρ s) (ρ u) (γ y) := by
    simpa [w] using hY.relabel ρ.symm γ.symm
  have FY (Y : Agent → Finset Good) :
      fundedCount v e (relabelAllocation ρ.symm γ.symm Y) =
        fundedCount w (γ.symm e) Y := by
    simpa [w] using relabel_fundedCount ρ.symm γ.symm w (γ.symm e) Y
  have CY (Y : Agent → Finset Good) :
      clippedTotal v e (relabelAllocation ρ.symm γ.symm Y) =
        clippedTotal w (γ.symm e) Y := by
    simpa [w] using relabel_clippedTotal ρ.symm γ.symm w (γ.symm e) Y
  have WY (Y : Agent → Finset Good) :
      deficientWidth v e (relabelAllocation ρ.symm γ.symm Y) =
        deficientWidth w (γ.symm e) Y := by
    simpa [w] using relabel_deficientWidth ρ.symm γ.symm w (γ.symm e) Y
  have RY (Y : Agent → Finset Good) :
      totalReceipt v (relabelAllocation ρ.symm γ.symm Y) = totalReceipt w Y := by
    simpa [w] using relabel_totalReceipt ρ.symm γ.symm w Y
  have FX := relabel_fundedCount ρ γ v e X
  have CX := relabel_clippedTotal ρ γ v e X
  have WX := relabel_deficientWidth ρ γ v e X
  have RX := relabel_totalReceipt ρ γ v X
  refine ⟨hm.state.relabel ρ γ,?_,?_,?_,?_⟩
  · intro Y s u y hY
    have h := hm.funded _ _ _ _ (pull hY)
    simpa only [FY,← FX] using h
  · intro Y s u y hY hF
    have hFo : fundedCount v e (relabelAllocation ρ.symm γ.symm Y) =
        fundedCount v e X := (FY Y).trans (hF.trans FX)
    have h := hm.clipped _ _ _ _ (pull hY) hFo
    simpa only [CY,← CX] using h
  · intro Y s u y hY hF hC
    have hFo : fundedCount v e (relabelAllocation ρ.symm γ.symm Y) =
        fundedCount v e X := (FY Y).trans (hF.trans FX)
    have hCo : clippedTotal v e (relabelAllocation ρ.symm γ.symm Y) =
        clippedTotal v e X := (CY Y).trans (hC.trans CX)
    have h := hm.width _ _ _ _ (pull hY) hFo hCo
    simpa only [WY,← WX] using h
  · intro Y s u y hY hF hC hW
    have hFo : fundedCount v e (relabelAllocation ρ.symm γ.symm Y) =
        fundedCount v e X := (FY Y).trans (hF.trans FX)
    have hCo : clippedTotal v e (relabelAllocation ρ.symm γ.symm Y) =
        clippedTotal v e X := (CY Y).trans (hC.trans CX)
    have hWo : deficientWidth v e (relabelAllocation ρ.symm γ.symm Y) =
        deficientWidth v e X := (WY Y).trans (hW.trans WX)
    have h := hm.raw _ _ _ _ (pull hY) hFo hCo hWo
    simpa only [RY,← RX] using h

end Pro4AllShared


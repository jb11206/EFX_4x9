import EFXFourThird.LowerCapYQuartetCCrop

/-! In the D-only wing, the genuine C-cheapest physical deletion is the
greatest C head of the old quartet, also when a cheapest price is zero. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_y_quartet_C_max_literal_head
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    {t : Good} (ht : t ∈ K) (tMin : ∀ g ∈ K, v 2 t ≤ v 2 g)
    {g : Good} (hg : g ∈ insert y K) :
    value v 2 ((insert y K).erase g) ≤ value v 2 (insert y (K.erase t)) := by
  have tny : t ≠ y := fun he => cut.k_ne_y (he ▸ ht)
  have tIn : t ∈ insert y K := Finset.mem_insert_of_mem ht
  have hcut : (insert y K).erase t = insert y (K.erase t) :=
    Finset.erase_insert_of_ne tny.symm
  have hprice : v 2 t ≤ v 2 g := by
    rcases Finset.mem_insert.mp hg with he | he
    · subst g
      exact ctx.favorites 2 t
    · exact tMin g he
  have vt := value_erase v 2 t (insert y K) tIn
  have vg := value_erase v 2 g (insert y K) hg
  rw [hcut] at vt
  linarith

theorem lower_cap_y_quartet_all_C_heads_after_failed_crop
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (aPay : ∀ g ∈ insert y K, value v 0 ((insert y K).erase g) ≤ v 0 x) :
    HasCompleteEFX v ∨
      (v 2 y < value v 2 P ∧
        ∀ g ∈ insert y K, value v 2 ((insert y K).erase g) < value v 2 P) := by
  rcases lower_cap_y_quartet_C_cheapest_crop ctx cut qL qMax dCap aPay with yes | debt
  · exact Or.inl yes
  · right
    obtain ⟨t,ht,hMin,co⟩ := debt
    constructor
    · exact (atom_le_whole_of_member ctx.nonnegative 2 _ (Finset.mem_insert_self _ _)).trans_lt co
    · intro g hg
      exact (lower_cap_y_quartet_C_max_literal_head ctx cut ht hMin hg).trans_lt co

end EFXFourThird

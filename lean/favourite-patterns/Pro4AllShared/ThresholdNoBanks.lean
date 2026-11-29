import Pro4AllShared.ThresholdScalar

/-!
# The no-disjoint-native-banks threshold sector

UNCHECKED SOURCE. This is the decreasing physical-head argument in the
infinite-width paragraph of the pinned asymmetric threshold master.
A minimum-cardinality native subpacket replaces the iterative crop sequence:
every further physical deletion would strictly reduce its cardinality,
even if that deleted good is worth zero to the observer.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

/-- A charged side affordable to the cutter supplies a complete allocation
when no disjoint native bank system exists. The native subpacket is chosen
with least physical size among all noncutter sponsors. -/
theorem no_banks_native_seed_complete
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (noBanks : ¬ ∃ i j P Q, PaidBanks v f (thresholdResidue e h) i j P Q)
    {a : Agent} {U : Finset Good}
    (hU : U ⊆ thresholdResidue e h)
    (hA : value v a U ≤ value v a (thresholdResidue e h \ U))
    (seed : ∃ b, b ≠ a ∧ StrictPaid v f b U) :
    HasCompleteEFX v := by
  classical
  let Size (n : ℕ) : Prop :=
    ∃ b : Agent, ∃ W : Finset Good,
      b ≠ a ∧ W ⊆ U ∧ StrictPaid v f b W ∧ W.card = n
  have sizes : ∃ n, Size n := by
    obtain ⟨b, hba, hp⟩ := seed
    exact ⟨U.card, b, U, hba, (fun _ hg => hg), hp, rfl⟩
  obtain ⟨b, W, hba, hWU, paidW, hWcard⟩ := Nat.find_spec sizes
  have hmin (j : Agent) (Z : Finset Good) (hja : j ≠ a)
      (hZU : Z ⊆ U) (hp : StrictPaid v f j Z) : W.card ≤ Z.card := by
    rw [hWcard]
    exact Nat.find_min' sizes ⟨j, Z, hja, hZU, hp, rfl⟩
  have hWR : W ⊆ thresholdResidue e h := fun g hg => hU (hWU hg)
  let C := thresholdResidue e h \ W
  have stock : ScalarStock (thresholdResidue e h) C W :=
    threshold_complement_stock hWR
  have hcomplement : thresholdResidue e h \ U ⊆ C := by
    intro g hg
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hg).1, ?_⟩
    intro hgW
    exact (Finset.mem_sdiff.mp hg).2 (hWU hgW)
  have hAW : value v a W ≤ value v a C :=
    (value_mono_nonnegative ctx.nonnegative a hWU).trans
      (hA.trans (value_mono_nonnegative ctx.nonnegative a hcomplement))
  have capsC (j : Agent) : value v j C ≤ f j :=
    no_banks_disjoint_cap noBanks hWR stock.left_subset stock.disjoint.symm paidW j
  have capsW (j : Agent) (hja : j ≠ a) : HeadBound v j W (f j) := by
    intro t ht
    by_contra! veto
    have hZU : W.erase t ⊆ U :=
      fun g hg => hWU (Finset.mem_of_mem_erase hg)
    have hsmall := hmin j (W.erase t) hja hZU veto
    have herase := Finset.card_erase_of_mem ht
    have hpositive : 0 < W.card := Finset.card_pos.mpr ⟨t, ht⟩
    omega
  have hpaid : f b < value v b W := paidW
  apply threshold_two_active_complete ctx hba.symm stock
  · intro t ht
    exact (value_erase_le v ctx.nonnegative a W t ht).trans hAW
  · intro t ht
    exact (value_erase_le v ctx.nonnegative b C t ht).trans
      ((capsC b).trans hpaid.le)
  · intro j hja _
    refine ⟨?_, capsW j hja⟩
    intro t ht
    exact (value_erase_le v ctx.nonnegative j C t ht).trans (capsC j)

/-- A literal external veto of a scalar side is an affordable native seed.
The opposite whole side is contained in the cutter's eventual complement. -/
theorem no_banks_charged_scalar_head_complete
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (noBanks : ¬ ∃ i j P Q, PaidBanks v f (thresholdResidue e h) i j P Q)
    {a b : Agent} {S T : Finset Good}
    (stock : ScalarStock (thresholdResidue e h) S T)
    (scalar : ScalarIsEFX v a S T)
    (hba : b ≠ a) (t : Good) (ht : t ∈ T)
    (paid : StrictPaid v f b (T.erase t)) :
    HasCompleteEFX v := by
  have hU : T.erase t ⊆ thresholdResidue e h :=
    fun g hg => stock.right_subset (Finset.mem_of_mem_erase hg)
  have hScomp : S ⊆ thresholdResidue e h \ T.erase t := by
    intro g hg
    refine Finset.mem_sdiff.mpr ⟨stock.left_subset hg, ?_⟩
    intro hgT
    exact Finset.disjoint_left.mp stock.disjoint hg (Finset.mem_of_mem_erase hgT)
  have cash : value v a (T.erase t) ≤
      value v a (thresholdResidue e h \ T.erase t) :=
    (scalar.2 t ht).trans (value_mono_nonnegative ctx.nonnegative a hScomp)
  exact no_banks_native_seed_complete ctx noBanks hU cash ⟨b, hba, paid⟩

/-- The complete infinite-width threshold sector, with no remaining callback. -/
theorem no_banks_threshold_complete : NoBanksThresholdCase := by
  classical
  intro v e h o f ctx noBanks
  obtain ⟨S, T, stock, scalar⟩ :=
    threshold_scalar_cut_exists v ctx.nonnegative (0 : Agent) (thresholdResidue e h)
  by_cases caps : ∀ i, i ≠ (0 : Agent) →
      HeadBound v i S (f i) ∧ HeadBound v i T (f i)
  · obtain ⟨b, hb⟩ := exists_ne (0 : Agent)
    exact threshold_scalar_chooser_complete ctx hb.symm stock scalar
      (fun i hi _ => caps i hi)
  · have some_veto : ∃ i : Agent, i ≠ (0 : Agent) ∧
        ((∃ t ∈ S, f i < value v i (S.erase t)) ∨
         (∃ t ∈ T, f i < value v i (T.erase t))) := by
      by_contra hn
      apply caps
      intro i hi
      constructor
      · intro t ht
        by_contra! veto
        exact hn ⟨i, hi, Or.inl ⟨t, ht, veto⟩⟩
      · intro t ht
        by_contra! veto
        exact hn ⟨i, hi, Or.inr ⟨t, ht, veto⟩⟩
    obtain ⟨b, hb, veto⟩ := some_veto
    rcases veto with ⟨t, ht, hp⟩ | ⟨t, ht, hp⟩
    · exact no_banks_charged_scalar_head_complete ctx noBanks
        stock.symm scalar.symm hb t ht hp
    · exact no_banks_charged_scalar_head_complete ctx noBanks
        stock scalar hb t ht hp

end Pro4AllShared


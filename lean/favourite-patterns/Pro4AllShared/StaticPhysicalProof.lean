import Pro4AllShared.EightSafeGeometry

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

macro "static_nine_inventory" : tactic => `(tactic|
  (constructor
   · intro g hg i
     fin_cases g <;> norm_num at hg
     all_goals fin_cases i <;> decide
   · intro g hg
     fin_cases g <;> norm_num at hg
     all_goals
       first
       | refine ⟨0, by decide, ?_⟩
       | refine ⟨1, by decide, ?_⟩
       | refine ⟨2, by decide, ?_⟩
       | refine ⟨3, by decide, ?_⟩
     all_goals
       intro i hi
       fin_cases i <;> norm_num at hi <;> decide))

macro "static_nine_complete" : tactic => `(tactic|
  (apply complete_of_disjoint_cover (by decide)
   intro g
   fin_cases g <;> first
   | exact ⟨0, by decide⟩
   | exact ⟨1, by decide⟩
   | exact ⟨2, by decide⟩
   | exact ⟨3, by decide⟩))

end Pro4AllShared

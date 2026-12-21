module

public import TreeVariance.Double

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

set_option maxHeartbeats 24000000 in
/-- The two small families left after removing the exponential tails.
All remaining comparisons are exact rational arithmetic. -/
lemma short_comparison {k l : ℕ} (lo : 1 ≤ k) (m : k ≤ l) (hi : l ≤ 9) :
    Hval k l + starGap ≤ starVal (k+(l+1)) ∧
    Jval k l + starGap ≤ starVal (k+(1+(l+1))) := by
  have h := m.trans hi
  interval_cases k <;> interval_cases l <;>
    norm_num [Hval,Jval,q,starGap,starVal,gain]

end Tree
end TV

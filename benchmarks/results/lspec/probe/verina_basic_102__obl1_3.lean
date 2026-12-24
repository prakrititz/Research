/- exit: on exit the invariant and the negated guard imply the postcondition
UNPROVED: the automation hit a Lean resource limit ((deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached); the statement itself is well-formed

unsolved:

-/
theorem probe (nums : Array Int) (target : Int) (i : Nat) (a : Nat) (b : Nat) (found : Bool) (h_precond : twoSum_precond nums target) (h1i : ((i ≤ nums.size) ∧ (((found = true) → ((a < b) ∧ ((b < nums.size) ∧ (((nums[a]! + nums[b]!) = target) ∧ ((∀ i' j', (i' < a) → ((i' < j') → ((j' < nums.size) → ((nums[i']! + nums[j']!) ≠ target)))) ∧ (∀ j', (a < j') → ((j' < b) → ((nums[a]! + nums[j']!) ≠ target)))))))) ∧ ((found = false) → (∀ i' j', (i' < i) → ((i' < j') → ((j' < nums.size) → ((nums[i']! + nums[j']!) ≠ target)))))))) (h1g : ¬ ((i < nums.size) ∧ (found = false))) :
    twoSum_postcond nums target ((a, b)) h_precond := by
  sorry

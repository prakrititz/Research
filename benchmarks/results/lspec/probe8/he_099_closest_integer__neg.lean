theorem probe (value : String) (q : Rat) (h_precond : closestInteger_precond value) (h1 : q = parseDec value) (h3 : ¬ (q ≥ 0)) :
    closestInteger_postcond value (Rat.ceil (q - (1 / 2))) h_precond := by
  sorry

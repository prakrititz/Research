theorem probe (decimal : Nat) (h_precond : decimalToBinary_precond decimal) :
    decimalToBinary_postcond decimal (String.mk (['d', 'b'] ++ Nat.toDigits 2 decimal ++ ['d', 'b'])) h_precond := by
  (try unfold decimalToBinary_postcond decimalToBinary_precond at *)
  (try simp only [Refine.string_toList_mk])
  have h1 := Refine.toDigits2_all01 decimal
  have h2 := Refine.foldl_toDigits2 decimal
  have h3 := Refine.toDigits2_zero decimal
  have h4 := Refine.toDigits2_head decimal
  have h5 := Refine.toDigits_length_pos 2 decimal
  generalize Nat.toDigits 2 decimal = L at *
  simp [List.drop_append, List.take_append, isBinary] <;> (try omega) <;> (try simp_all) <;> (try omega)

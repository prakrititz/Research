theorem probe (decimal : Nat) (h_precond : decimalToBinary_precond decimal) :
    decimalToBinary_postcond decimal (String.mk (['d', 'b'] ++ Nat.toDigits 2 decimal ++ ['d', 'b'])) h_precond := by
  unfold decimalToBinary_postcond
  simp only [Refine.string_toList_mk]
  have h1 := Refine.toDigits2_all01 decimal
  have h2 := Refine.foldl_toDigits2 decimal
  have h3 := Refine.toDigits2_zero decimal
  have h4 := Refine.toDigits2_head decimal
  have h5 := Refine.toDigits_length_pos 2 decimal
  generalize Nat.toDigits 2 decimal = L at *
  have e1 : ((['d', 'b'] ++ L ++ ['d', 'b']).drop 2).take ((['d', 'b'] ++ L ++ ['d', 'b']).length - 4) = L := by
    simp
  have e2 : (['d', 'b'] ++ L ++ ['d', 'b']).drop ((['d', 'b'] ++ L ++ ['d', 'b']).length - 2) = ['d', 'b'] := by
    simp [List.drop_append]
  simp only [e1, e2, isBinary]
  refine ⟨by simp; omega, by simp, rfl, h1, h2, h3, h4⟩

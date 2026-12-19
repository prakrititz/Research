theorem probe_r0_obl2_0 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) :
    (fun (i : Nat) (seen : List Int) (ans : Option Int) => (i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))))))) (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.2 ∧ (fun (i : Nat) (seen : List Int) (ans : Option Int) => lst.length - i) (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.2 < (lst.length - i) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := Refine.first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := Refine.first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | exact ⟨_fd.1, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r1_obl3_0 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) :
    (fun (i : Nat) (seen : List Int) (ans : Option Int) => (i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))))))) (((i + 1, seen ++ [lst[i]!], some lst[i]!))).1 (((i + 1, seen ++ [lst[i]!], some lst[i]!))).2.1 (((i + 1, seen ++ [lst[i]!], some lst[i]!))).2.2 ∧ (fun (i : Nat) (seen : List Int) (ans : Option Int) => lst.length - i) (((i + 1, seen ++ [lst[i]!], some lst[i]!))).1 (((i + 1, seen ++ [lst[i]!], some lst[i]!))).2.1 (((i + 1, seen ++ [lst[i]!], some lst[i]!))).2.2 < (lst.length - i) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := Refine.first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := Refine.first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | exact ⟨_fd.1, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r2_obl3_0 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) :
    (fun (i : Nat) (seen : List Int) (ans : Option Int) => (i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))))))) (((i + 1, lst.take (i + 1), some lst[i]!))).1 (((i + 1, lst.take (i + 1), some lst[i]!))).2.1 (((i + 1, lst.take (i + 1), some lst[i]!))).2.2 ∧ (fun (i : Nat) (seen : List Int) (ans : Option Int) => lst.length - i) (((i + 1, lst.take (i + 1), some lst[i]!))).1 (((i + 1, lst.take (i + 1), some lst[i]!))).2.1 (((i + 1, lst.take (i + 1), some lst[i]!))).2.2 < (lst.length - i) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := Refine.first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := Refine.first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | exact ⟨_fd.1, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r3_obl5_0 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) :
    (fun (x : Int) => ((lst.count x) > 1) ∧ (((secondOccIdx lst x) < (i + 1)) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))) (lst[i]!) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := Refine.first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := Refine.first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | exact ⟨_fd.1, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r4_obl8_0 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (d : Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) (h5 : (d = lst[i]!)) :
    (fun (x : Int) => ((lst.count x) > 1) ∧ (((secondOccIdx lst x) < (i + 1)) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))) (d) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := Refine.first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := Refine.first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | exact ⟨_fd.1, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r5_obl8_0 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (d : Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) (h5 : (d = lst[i]!)) :
    (fun (x : Int) => ((lst.count x) > 1) ∧ (((secondOccIdx lst x) < (i + 1)) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))) (lst[i]!) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := Refine.first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := Refine.first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | exact ⟨_fd.1, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r6_obl10_0 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (d : Int) (k : Nat) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) (h5 : (d = lst[i]!)) (h8 : ((k < i) ∧ (lst[k]! = d))) :
    (fun (x : Int) => ((lst.count x) > 1) ∧ (((secondOccIdx lst x) < (i + 1)) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))) (d) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := Refine.first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := Refine.first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | exact ⟨_fd.1, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r7_obl10_0 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (d : Int) (k : Nat) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) (h5 : (d = lst[i]!)) (h8 : ((k < i) ∧ (lst[k]! = d))) :
    (fun (x : Int) => ((lst.count x) > 1) ∧ (((secondOccIdx lst x) < (i + 1)) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))) (lst[i]!) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := Refine.first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := Refine.first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | exact ⟨_fd.1, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)



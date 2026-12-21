namespace Refine

/-- balanced by the opening `o` and closing `c`: no prefix closes more than it opens, and the counts agree -/
@[reducible] def balancedBy {α : Type} [DecidableEq α] (o c : α) (l : List α) : Prop :=
  (∀ k, k ≤ l.length → (l.take k).count c ≤ (l.take k).count o) ∧ l.count o = l.count c

end Refine
open Refine

/-- a balanced list (by `o` and `c`) followed by another is balanced -/
theorem bal_append {α : Type} [DecidableEq α] (o c : α) (a b : List α)
    (ha : (∀ j, j ≤ a.length → (a.take j).count c ≤ (a.take j).count o) ∧ a.count o = a.count c)
    (hb : (∀ j, j ≤ b.length → (b.take j).count c ≤ (b.take j).count o) ∧ b.count o = b.count c) :
    (∀ j, j ≤ (a ++ b).length → ((a ++ b).take j).count c ≤ ((a ++ b).take j).count o) ∧
      (a ++ b).count o = (a ++ b).count c := by
  refine ⟨fun j hj => ?_, by simp only [List.count_append]; omega⟩
  by_cases hja : j ≤ a.length
  · rw [List.take_append_of_le_length hja]; exact ha.1 j hja
  · rw [List.take_append, List.take_of_length_le (by omega), List.count_append, List.count_append]
    have := hb.1 (j - a.length) (by simp at hj; omega)
    omega

/-- the open group `cur` extended by one element still has no balanced proper non-empty prefix, and `cur` itself
(when not empty) is not balanced -/
theorem min_extend {α : Type} [DecidableEq α] (o c : α) (cur : List α) (x : α)
    (h6 : cur = [] ∨ (¬ ((∀ j, j ≤ cur.length → (cur.take j).count c ≤ (cur.take j).count o) ∧ cur.count o = cur.count c) ∧
      ∀ k, k < cur.length → 0 < k →
        ¬ ((∀ j, j ≤ (cur.take k).length → ((cur.take k).take j).count c ≤ ((cur.take k).take j).count o) ∧
          (cur.take k).count o = (cur.take k).count c))) :
    ∀ k, k < (cur ++ [x]).length → 0 < k →
      ¬ ((∀ j, j ≤ ((cur ++ [x]).take k).length → (((cur ++ [x]).take k).take j).count c ≤ (((cur ++ [x]).take k).take j).count o) ∧
        ((cur ++ [x]).take k).count o = ((cur ++ [x]).take k).count c) := by
  intro k hk hk0
  simp only [List.length_append, List.length_singleton] at hk
  have hkl : k ≤ cur.length := by omega
  rw [List.take_append_of_le_length hkl]
  rcases h6 with h | ⟨hnb, hmin⟩
  · subst h; simp at hkl; omega
  · rcases Nat.lt_or_ge k cur.length with h | h
    · exact hmin k h hk0
    · have : k = cur.length := by omega
      subst this; rw [List.take_length]; exact hnb

/-- the open group keeps "never more `c` than `o` in a prefix" when the next element is added, if the whole input
`F` is balanced and the closed groups before it are -/
theorem prefix_extend {α : Type} [DecidableEq α] (o c : α) (F pre cur : List α) (x : α) (i : ℕ)
    (hF : ∀ j, j ≤ F.length → (F.take j).count c ≤ (F.take j).count o) (hi : i < F.length)
    (heq : pre ++ (cur ++ [x]) = F.take (i + 1)) (hpre : pre.count o = pre.count c)
    (h5 : ∀ k, k ≤ cur.length → (cur.take k).count c ≤ (cur.take k).count o) :
    ∀ k, k ≤ (cur ++ [x]).length → ((cur ++ [x]).take k).count c ≤ ((cur ++ [x]).take k).count o := by
  intro k hk
  by_cases hkl : k ≤ cur.length
  · rw [List.take_append_of_le_length hkl]; exact h5 k hkl
  · have : k = (cur ++ [x]).length := by simp at hk ⊢; omega
    subst this
    rw [List.take_length]
    have h := hF (i + 1) (by omega)
    rw [← heq] at h
    simp only [List.count_append] at h ⊢
    omega


/-- separating balanced groups with the groups kept as strings and the open group `curr` (GPT-5.4's invariant,
he_001, 2026-12-21): the next element closes a group (`curr ++ [x]` balanced) -/
theorem groups_str_close (o c : Char) (F curr : List Char) (groups : List String) (i : ℕ) (hF : balancedBy o c F) (hi : i < F.length) (h1 : (i ≤ F.length) ∧ ((((groups).map String.toList).flatten ++ (curr) = F.take (i)) ∧ (balancedBy o c (((groups).map String.toList).flatten) ∧ ((∀ g ∈ (groups), (g.length > 0) ∧ (balancedBy o c (g.toList) ∧ (∀ k, (k < g.length) → ((0 < k) → (¬ balancedBy o c (g.toList.take k)))))) ∧ ((∀ k, (k ≤ (curr).length) → (((((curr).take k).count c) ≤ (((curr).take k).count o)))) ∧ (((curr) = []) ∨ ((¬ balancedBy o c (curr)) ∧ (∀ k, (k < (curr).length) → ((0 < k) → (¬ balancedBy o c ((curr).take k)))))))))))
    (hb : balancedBy o c (curr ++ [F[i]!])) :
    ((i + 1 ≤ F.length) ∧ ((((groups ++ [String.mk (curr ++ [F[i]!])]).map String.toList).flatten ++ (([] : List Char)) = F.take (i + 1)) ∧ (balancedBy o c (((groups ++ [String.mk (curr ++ [F[i]!])]).map String.toList).flatten) ∧ ((∀ g ∈ (groups ++ [String.mk (curr ++ [F[i]!])]), (g.length > 0) ∧ (balancedBy o c (g.toList) ∧ (∀ k, (k < g.length) → ((0 < k) → (¬ balancedBy o c (g.toList.take k)))))) ∧ ((∀ k, (k ≤ (([] : List Char)).length) → (((((([] : List Char)).take k).count c) ≤ (((([] : List Char)).take k).count o)))) ∧ (((([] : List Char)) = []) ∨ ((¬ balancedBy o c (([] : List Char))) ∧ (∀ k, (k < (([] : List Char)).length) → ((0 < k) → (¬ balancedBy o c ((([] : List Char)).take k))))))))))) ∧ F.length - (i + 1) < F.length - i := by
  obtain ⟨_, h2, h3, h4, _, h6⟩ := h1
  have hfi : F.take (i + 1) = F.take i ++ [F[i]!] := Refine.take_succ_bang F i hi
  have hmk : (String.mk (curr ++ [F[i]!])).toList = curr ++ [F[i]!] := Refine.string_toList_mk _
  have hflat : ((groups ++ [String.mk (curr ++ [F[i]!])]).map String.toList).flatten =
      (groups.map String.toList).flatten ++ (curr ++ [F[i]!]) := by
    rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton, hmk]
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, Or.inl rfl⟩, by omega⟩
  · rw [hflat, List.append_nil, hfi, ← h2, List.append_assoc]
  · rw [hflat]; exact bal_append o c _ _ h3 hb
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h4 g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      rw [Refine.string_length_mk, hmk]
      exact ⟨by simp, hb, min_extend o c curr _ h6⟩
  · intro k hk
    simp only [List.length_nil, Nat.le_zero] at hk
    subst hk; simp

/-- the same, when the next element does not close the group: it joins `curr` -/
theorem groups_str_open (o c : Char) (F curr : List Char) (groups : List String) (i : ℕ) (hF : balancedBy o c F) (hi : i < F.length) (h1 : (i ≤ F.length) ∧ ((((groups).map String.toList).flatten ++ (curr) = F.take (i)) ∧ (balancedBy o c (((groups).map String.toList).flatten) ∧ ((∀ g ∈ (groups), (g.length > 0) ∧ (balancedBy o c (g.toList) ∧ (∀ k, (k < g.length) → ((0 < k) → (¬ balancedBy o c (g.toList.take k)))))) ∧ ((∀ k, (k ≤ (curr).length) → (((((curr).take k).count c) ≤ (((curr).take k).count o)))) ∧ (((curr) = []) ∨ ((¬ balancedBy o c (curr)) ∧ (∀ k, (k < (curr).length) → ((0 < k) → (¬ balancedBy o c ((curr).take k)))))))))))
    (hb : ¬ balancedBy o c (curr ++ [F[i]!])) :
    ((i + 1 ≤ F.length) ∧ ((((groups).map String.toList).flatten ++ (curr ++ [F[i]!]) = F.take (i + 1)) ∧ (balancedBy o c (((groups).map String.toList).flatten) ∧ ((∀ g ∈ (groups), (g.length > 0) ∧ (balancedBy o c (g.toList) ∧ (∀ k, (k < g.length) → ((0 < k) → (¬ balancedBy o c (g.toList.take k)))))) ∧ ((∀ k, (k ≤ (curr ++ [F[i]!]).length) → (((((curr ++ [F[i]!]).take k).count c) ≤ (((curr ++ [F[i]!]).take k).count o)))) ∧ (((curr ++ [F[i]!]) = []) ∨ ((¬ balancedBy o c (curr ++ [F[i]!])) ∧ (∀ k, (k < (curr ++ [F[i]!]).length) → ((0 < k) → (¬ balancedBy o c ((curr ++ [F[i]!]).take k))))))))))) ∧ F.length - (i + 1) < F.length - i := by
  obtain ⟨_, h2, h3, h4, h5, h6⟩ := h1
  have hfi : F.take (i + 1) = F.take i ++ [F[i]!] := Refine.take_succ_bang F i hi
  have heq : (groups.map String.toList).flatten ++ (curr ++ [F[i]!]) = F.take (i + 1) := by
    rw [hfi, ← h2, List.append_assoc]
  exact ⟨⟨by omega, heq, h3, h4, prefix_extend o c F _ curr _ i hF.1 hi heq h3.2 h5,
    Or.inr ⟨hb, min_extend o c curr _ h6⟩⟩, by omega⟩

set_option maxHeartbeats 400000 in
theorem probe (paren_string : String) (i : Nat) (groups : List String) (curr : List Char) (h_precond : separateParenGroups_precond paren_string) (h1i : ((i ≤ (paren_string.toList.filter (fun c => c != ' ')).length) ∧ ((((groups.map String.toList).flatten ++ curr) = ((paren_string.toList.filter (fun c => c != ' ')).take i)) ∧ ((isBalanced (groups.map String.toList).flatten) ∧ ((∀ g ∈ groups, (g.length > 0) ∧ ((isBalanced g.toList) ∧ (∀ k, (k < g.length) → ((0 < k) → (¬ (isBalanced (g.toList.take k))))))) ∧ ((∀ k, (k ≤ curr.length) → (((curr.take k).count ')') ≤ ((curr.take k).count '('))) ∧ ((curr = []) ∨ ((¬ (isBalanced curr)) ∧ (∀ k, (k < curr.length) → ((0 < k) → (¬ (isBalanced (curr.take k))))))))))))) (h1g : (i < (paren_string.toList.filter (fun c => c != ' ')).length)) :
    (fun (i : Nat) (groups : List String) (curr : List Char) => (i ≤ (paren_string.toList.filter (fun c => c != ' ')).length) ∧ ((((groups.map String.toList).flatten ++ curr) = ((paren_string.toList.filter (fun c => c != ' ')).take i)) ∧ ((isBalanced (groups.map String.toList).flatten) ∧ ((∀ g ∈ groups, (g.length > 0) ∧ ((isBalanced g.toList) ∧ (∀ k, (k < g.length) → ((0 < k) → (¬ (isBalanced (g.toList.take k))))))) ∧ ((∀ k, (k ≤ curr.length) → (((curr.take k).count ')') ≤ ((curr.take k).count '('))) ∧ ((curr = []) ∨ ((¬ (isBalanced curr)) ∧ (∀ k, (k < curr.length) → ((0 < k) → (¬ (isBalanced (curr.take k)))))))))))) ((let s := paren_string.toList.filter (fun c => c != ' '); let new_curr := curr ++ [s[i]!]; (i + 1, if isBalanced new_curr then groups ++ [String.mk new_curr] else groups, if isBalanced new_curr then [] else new_curr))).1 ((let s := paren_string.toList.filter (fun c => c != ' '); let new_curr := curr ++ [s[i]!]; (i + 1, if isBalanced new_curr then groups ++ [String.mk new_curr] else groups, if isBalanced new_curr then [] else new_curr))).2.1 ((let s := paren_string.toList.filter (fun c => c != ' '); let new_curr := curr ++ [s[i]!]; (i + 1, if isBalanced new_curr then groups ++ [String.mk new_curr] else groups, if isBalanced new_curr then [] else new_curr))).2.2 ∧ (fun (i : Nat) (groups : List String) (curr : List Char) => (paren_string.toList.filter (fun c => c != ' ')).length - i) ((let s := paren_string.toList.filter (fun c => c != ' '); let new_curr := curr ++ [s[i]!]; (i + 1, if isBalanced new_curr then groups ++ [String.mk new_curr] else groups, if isBalanced new_curr then [] else new_curr))).1 ((let s := paren_string.toList.filter (fun c => c != ' '); let new_curr := curr ++ [s[i]!]; (i + 1, if isBalanced new_curr then groups ++ [String.mk new_curr] else groups, if isBalanced new_curr then [] else new_curr))).2.1 ((let s := paren_string.toList.filter (fun c => c != ' '); let new_curr := curr ++ [s[i]!]; (i + 1, if isBalanced new_curr then groups ++ [String.mk new_curr] else groups, if isBalanced new_curr then [] else new_curr))).2.2 < ((paren_string.toList.filter (fun c => c != ' ')).length - i) := by
  (try dsimp only)
  split_ifs with _hb
  · exact groups_str_close _ _ _ _ _ _ (by first | exact h_precond.1 | assumption) (by assumption) (by assumption) _hb
  · exact groups_str_open _ _ _ _ _ _ (by first | exact h_precond.1 | assumption) (by assumption) (by assumption) _hb

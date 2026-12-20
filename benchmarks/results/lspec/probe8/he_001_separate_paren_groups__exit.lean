theorem groups_flatten_bal {α : Type} [DecidableEq α] [Inhabited α] (o c : α) : ∀ (groups : List (List α)), (∀ g ∈ groups, ((∀ j, j ≤ (g).length → ((g).take j).count c ≤ ((g).take j).count o) ∧ (g).count o = (g).count c)) → groups.flatten.count o = groups.flatten.count c := by
  intro groups
  induction groups with
  | nil => intro _; simp
  | cons g t ih =>
    intro h
    have hg := h g (List.mem_cons_self)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatten_cons, List.count_append]
    rw [ht, hg.2]

theorem groups_step_close {α : Type} [DecidableEq α] [Inhabited α] (o c : α) : ∀ (F : List α) (i : Nat) (cur : List α) (groups : List (List α)), ((∀ j, j ≤ (F).length → ((F).take j).count c ≤ ((F).take j).count o) ∧ (F).count o = (F).count c) → i < F.length → (i ≤ F.length ∧ (groups).flatten ++ (cur) = F.take i ∧ (∀ g ∈ groups, g ≠ [] ∧ ((∀ j, j ≤ (g).length → ((g).take j).count c ≤ ((g).take j).count o) ∧ (g).count o = (g).count c) ∧ ∀ k, k < g.length → 0 < k → ¬ ((∀ j, j ≤ (g.take k).length → ((g.take k).take j).count c ≤ ((g.take k).take j).count o) ∧ (g.take k).count o = (g.take k).count c)) ∧ ∀ k, 0 < k → k ≤ (cur).length → ((cur).take k).count c < ((cur).take k).count o) → (cur ++ [F[i]!]).count o = (cur ++ [F[i]!]).count c → ((i + 1) ≤ F.length ∧ ((groups ++ [cur ++ [F[i]!]])).flatten ++ ([]) = F.take (i + 1) ∧ (∀ g ∈ (groups ++ [cur ++ [F[i]!]]), g ≠ [] ∧ ((∀ j, j ≤ (g).length → ((g).take j).count c ≤ ((g).take j).count o) ∧ (g).count o = (g).count c) ∧ ∀ k, k < g.length → 0 < k → ¬ ((∀ j, j ≤ (g.take k).length → ((g.take k).take j).count c ≤ ((g.take k).take j).count o) ∧ (g.take k).count o = (g.take k).count c)) ∧ ∀ k, 0 < k → k ≤ ([] : List α).length → (([] : List α).take k).count c < (([] : List α).take k).count o) := by
  intro F i cur groups hF hi ⟨hile, hflat, hgroups, hcur⟩ hcl
  have hfi : F.take (i + 1) = F.take i ++ [F[i]!] := Refine.take_succ_bang F i hi
  have hl : (cur ++ [F[i]!]).length = cur.length + 1 := by simp
  have hcur' : ((∀ j, j ≤ (cur ++ [F[i]!]).length → ((cur ++ [F[i]!]).take j).count c ≤ ((cur ++ [F[i]!]).take j).count o) ∧ (cur ++ [F[i]!]).count o = (cur ++ [F[i]!]).count c) := by
    refine ⟨?_, hcl⟩
    intro k hk
    by_cases hkl : k ≤ cur.length
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · have := hcur k (by omega) hkl
        rw [List.take_append_of_le_length hkl]
        omega
    · have hk' : k = (cur ++ [F[i]!]).length := by omega
      subst hk'
      rw [List.take_length]
      omega
  have hminimal : ∀ k, k < (cur ++ [F[i]!]).length → 0 < k → ¬ ((∀ j, j ≤ ((cur ++ [F[i]!]).take k).length → (((cur ++ [F[i]!]).take k).take j).count c ≤ (((cur ++ [F[i]!]).take k).take j).count o) ∧ ((cur ++ [F[i]!]).take k).count o = ((cur ++ [F[i]!]).take k).count c) := by
    intro k hk hk0 hb
    have hkl : k ≤ cur.length := by omega
    rw [List.take_append_of_le_length hkl] at hb
    have h1 := hcur k hk0 hkl
    have h2 := hb.2
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hfi, List.flatten_append, ← hflat]
    simp
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hgroups g hg
    · have : g = cur ++ [F[i]!] := by simpa using hg
      subst this
      exact ⟨by simp, hcur', hminimal⟩
  · intro k hk hkl
    have : k ≤ 0 := by simpa using hkl
    omega

theorem groups_step_open {α : Type} [DecidableEq α] [Inhabited α] (o c : α) : ∀ (F : List α) (i : Nat) (cur : List α) (groups : List (List α)), ((∀ j, j ≤ (F).length → ((F).take j).count c ≤ ((F).take j).count o) ∧ (F).count o = (F).count c) → i < F.length → (i ≤ F.length ∧ (groups).flatten ++ (cur) = F.take i ∧ (∀ g ∈ groups, g ≠ [] ∧ ((∀ j, j ≤ (g).length → ((g).take j).count c ≤ ((g).take j).count o) ∧ (g).count o = (g).count c) ∧ ∀ k, k < g.length → 0 < k → ¬ ((∀ j, j ≤ (g.take k).length → ((g.take k).take j).count c ≤ ((g.take k).take j).count o) ∧ (g.take k).count o = (g.take k).count c)) ∧ ∀ k, 0 < k → k ≤ (cur).length → ((cur).take k).count c < ((cur).take k).count o) → ¬ (cur ++ [F[i]!]).count o = (cur ++ [F[i]!]).count c → ((i + 1) ≤ F.length ∧ (groups).flatten ++ ((cur ++ [F[i]!])) = F.take (i + 1) ∧ (∀ g ∈ groups, g ≠ [] ∧ ((∀ j, j ≤ (g).length → ((g).take j).count c ≤ ((g).take j).count o) ∧ (g).count o = (g).count c) ∧ ∀ k, k < g.length → 0 < k → ¬ ((∀ j, j ≤ (g.take k).length → ((g.take k).take j).count c ≤ ((g.take k).take j).count o) ∧ (g.take k).count o = (g.take k).count c)) ∧ ∀ k, 0 < k → k ≤ ((cur ++ [F[i]!])).length → (((cur ++ [F[i]!])).take k).count c < (((cur ++ [F[i]!])).take k).count o) := by
  intro F i cur groups hF hi ⟨hile, hflat, hgroups, hcur⟩ hne
  have hfi : F.take (i + 1) = F.take i ++ [F[i]!] := Refine.take_succ_bang F i hi
  have hflatbal := groups_flatten_bal o c groups (fun g hg => (hgroups g hg).2.1)
  have hpre : (F.take (i + 1)).count c ≤ (F.take (i + 1)).count o := hF.1 (i + 1) (by omega)
  have heq : F.take (i + 1) = groups.flatten ++ cur ++ [F[i]!] := by rw [hfi, ← hflat]
  rw [heq] at hpre
  simp only [List.count_append] at hpre hne
  have hsum : (cur ++ [F[i]!]).count c ≤ (cur ++ [F[i]!]).count o := by
    simp only [List.count_append]
    omega
  refine ⟨by omega, ?_, hgroups, ?_⟩
  · rw [hfi, ← hflat, List.append_assoc]
  · intro k hk hkl
    by_cases hkc : k ≤ cur.length
    · have htake : (cur ++ [F[i]!]).take k = cur.take k := List.take_append_of_le_length hkc
      rw [htake]
      exact hcur k hk hkc
    · have hl : (cur ++ [F[i]!]).length = cur.length + 1 := by simp
      have hk' : k = (cur ++ [F[i]!]).length := by omega
      subst hk'
      rw [List.take_length]
      simp only [List.count_append] at hsum ⊢
      omega

theorem groups_exit (o c : Char) : ∀ (F : List Char) (cur : List Char) (groups : List (List Char)), ((∀ j, j ≤ (F).length → ((F).take j).count c ≤ ((F).take j).count o) ∧ (F).count o = (F).count c) → (F.length ≤ F.length ∧ (groups).flatten ++ (cur) = F.take F.length ∧ (∀ g ∈ groups, g ≠ [] ∧ ((∀ j, j ≤ (g).length → ((g).take j).count c ≤ ((g).take j).count o) ∧ (g).count o = (g).count c) ∧ ∀ k, k < g.length → 0 < k → ¬ ((∀ j, j ≤ (g.take k).length → ((g.take k).take j).count c ≤ ((g.take k).take j).count o) ∧ (g.take k).count o = (g.take k).count c)) ∧ ∀ k, 0 < k → k ≤ (cur).length → ((cur).take k).count c < ((cur).take k).count o) → ((groups.map String.mk).map String.toList).flatten = F ∧ ∀ g ∈ groups.map String.mk, g.length > 0 ∧ ((∀ j, j ≤ (g.toList).length → ((g.toList).take j).count c ≤ ((g.toList).take j).count o) ∧ (g.toList).count o = (g.toList).count c) ∧ ∀ k, k < g.length → 0 < k → ¬ ((∀ j, j ≤ (g.toList.take k).length → ((g.toList.take k).take j).count c ≤ ((g.toList.take k).take j).count o) ∧ (g.toList.take k).count o = (g.toList.take k).count c) := by
  intro F cur groups hF ⟨_, hflat, hgroups, hcur⟩
  have hflatbal := groups_flatten_bal o c groups (fun g hg => (hgroups g hg).2.1)
  have hcurnil : cur = [] := by
    by_contra hne
    have hlen : 0 < cur.length := List.length_pos_iff.mpr hne
    have h1 := hcur cur.length hlen (le_refl _)
    rw [List.take_length] at h1
    rw [List.take_length] at hflat
    have hFtot : F.count o = F.count c := hF.2
    rw [← hflat] at hFtot
    simp only [List.count_append] at hFtot
    omega
  subst hcurnil
  have hF' : groups.flatten = F := by simpa [List.take_length] using hflat
  refine ⟨?_, ?_⟩
  · rw [List.map_map]
    have : (String.toList ∘ String.mk) = fun g => g := by
      funext g; simp [Function.comp, Refine.string_toList_mk]
    rw [this, List.map_id']
    exact hF'
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hne, hbal, hmin⟩ := hgroups g0 hg0
    rw [Refine.string_length_mk, Refine.string_toList_mk]
    refine ⟨List.length_pos_iff.mpr hne, hbal, hmin⟩

theorem probe (paren_string : String) (i : Nat) (cur : List Char) (groups : List (List Char)) (h_precond : separateParenGroups_precond paren_string) (h1i : ((i ≤ (paren_string.toList.filter (fun c => c != ' ')).length) ∧ (((groups.flatten ++ cur) = ((paren_string.toList.filter (fun c => c != ' ')).take i)) ∧ ((∀ g ∈ groups, (g ≠ []) ∧ ((isBalanced g) ∧ (∀ k, (k < g.length) → ((0 < k) → (¬ (isBalanced (g.take k))))))) ∧ (∀ k, (0 < k) → ((k ≤ cur.length) → (((cur.take k).count ')') < ((cur.take k).count '(')))))))) (h1g : ¬ (i < (paren_string.toList.filter (fun c => c != ' ')).length)) :
    separateParenGroups_postcond paren_string (groups.map String.mk) h_precond := by
  have _hF := h_precond.1
  obtain ⟨_hle, _hfl, _hg, _hc⟩ := h1i
  have _hi : i = (paren_string.toList.filter (fun c => c != ' ')).length := by omega
  rw [_hi] at _hfl
  exact groups_exit '(' ')' _ cur groups _hF ⟨le_refl _, _hfl, _hg, _hc⟩

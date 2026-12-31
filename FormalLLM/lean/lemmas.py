r"""Lemmas the tactic cascade may use, proved once in Lean (no ``sorry``; ``tests/test_lean_core.py`` checks that).

Each lemma is here because an obligation of a real derivation needed it and the stock cascade did not close the goal
(``benchmarks/datasets/lean_oracle.py`` lists such obligations; ``Reading Material/24`` has the table). They bridge the two ways a
list property is written: by members (``∀ x ∈ l, …``, how people state a specification) and by index (``∀ i, i < l.length →
… l[i]! …``, how an invariant over a counter is stated), and they unfold the prefix ``l.take (i + 1)`` by one element.
"""

LEMMAS = r'''
namespace Refine

theorem forall_mem_iff_idx {α : Type} [Inhabited α] (l : List α) (P : α → Prop) :
    (∀ x ∈ l, P x) ↔ ∀ k, k < l.length → P l[k]! := by
  constructor
  · intro h k hk
    have hmem : l[k]! ∈ l := by
      rw [getElem!_pos l k hk]; exact List.getElem_mem hk
    exact h _ hmem
  · intro h x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have := h k hk
    rwa [getElem!_pos l k hk] at this

theorem exists_mem_iff_idx {α : Type} [Inhabited α] (l : List α) (P : α → Prop) :
    (∃ x ∈ l, P x) ↔ ∃ k, k < l.length ∧ P l[k]! := by
  constructor
  · rintro ⟨x, hx, hp⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨k, hk, by rwa [getElem!_pos l k hk]⟩
  · rintro ⟨k, hk, hp⟩
    exact ⟨l[k]!, by rw [getElem!_pos l k hk]; exact List.getElem_mem hk, hp⟩

theorem mem_iff_idx {α : Type} [Inhabited α] (l : List α) (x : α) :
    x ∈ l ↔ ∃ k, k < l.length ∧ l[k]! = x := by
  have := exists_mem_iff_idx l (fun y => y = x)
  simpa using this

theorem getElem_bang_mem {α : Type} [Inhabited α] (l : List α) (k : Nat) (h : k < l.length) : l[k]! ∈ l := by
  rw [getElem!_pos l k h]; exact List.getElem_mem h

theorem getElem_bang_mem_take {α : Type} [Inhabited α] (l : List α) (k n : Nat) (hk : k < n) (hl : k < l.length) :
    l[k]! ∈ l.take n := by
  have h1 : k < (l.take n).length := by simp; omega
  rw [getElem!_pos l k hl]
  have h2 : l[k] = (l.take n)[k] := by simp [List.getElem_take]
  rw [h2]; exact List.getElem_mem h1

theorem head_mem_take_one {α : Type} [Inhabited α] (l : List α) (h : l ≠ []) : l[0]! ∈ l.take 1 := by
  cases l with
  | nil => contradiction
  | cons x xs => simp

theorem string_length_mk (l : List Char) : (String.mk l).length = l.length := String.length_ofList

theorem string_toList_mk (l : List Char) : (String.mk l).toList = l := String.toList_ofList

-- `String.mk` (deprecated) is `String.ofList`, for which the simp set has its rules (`ofList_nil`, `ofList_toList`)
theorem string_mk_eq_ofList (l : List Char) : String.mk l = String.ofList l := rfl

theorem take_succ_bang {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]!] := by
  rw [List.take_succ_eq_append_getElem h, getElem!_pos l i h]

theorem filter_take_succ_bang {α : Type} [Inhabited α] (p : α → Bool) (l : List α) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).filter p = (l.take i).filter p ++ (if p l[i]! = true then [l[i]!] else []) := by
  rw [take_succ_bang l i h, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]

theorem sorted_filter_range (n : Nat) (p : Nat → Bool) :
    ∀ i, i < ((List.range n).filter p).length - 1 → ((List.range n).filter p)[i]! < ((List.range n).filter p)[i + 1]! := by
  have hs : List.Pairwise (· < ·) ((List.range n).filter p) := (List.pairwise_lt_range).filter _
  intro i hi
  rw [List.pairwise_iff_getElem] at hs
  have hi' : i + 1 < ((List.range n).filter p).length := by omega
  have := hs i (i + 1) (by omega) hi' (by omega)
  rw [getElem!_pos _ i (by omega), getElem!_pos _ (i + 1) hi']
  exact this

theorem sum_take_succ_bang (l : List Int) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l[i]! := by
  rw [take_succ_bang l i h, List.sum_append]; simp

theorem head_bang_eq {α : Type} [Inhabited α] (l : List α) (h : l ≠ []) : l.head! = l[0]! := by
  cases l with
  | nil => contradiction
  | cons x xs => simp

theorem getElem_bang_append_lt {α : Type} [Inhabited α] (a b : List α) (k : Nat) (h : k < a.length) :
    (a ++ b)[k]! = a[k]! := by
  rw [getElem!_pos (a ++ b) k (by simp; omega), getElem!_pos a k h, List.getElem_append_left h]

theorem getElem_bang_append_length {α : Type} [Inhabited α] (a : List α) (x : α) :
    (a ++ [x])[a.length]! = x := by
  rw [getElem!_pos (a ++ [x]) a.length (by simp)]; simp

theorem take_string_length (s : String) : s.toList.take s.length = s.toList := by
  have h : s.toList.length = s.length := rfl
  rw [← h]; exact List.take_length

theorem exists_le_succ (P : Nat → Prop) (i : Nat) :
    (∃ k, k ≤ i + 1 ∧ P k) ↔ (∃ k, k ≤ i ∧ P k) ∨ P (i + 1) := by
  constructor
  · rintro ⟨k, hk, hp⟩
    by_cases h : k ≤ i
    · exact Or.inl ⟨k, h, hp⟩
    · have : k = i + 1 := by omega
      subst this; exact Or.inr hp
  · rintro (⟨k, hk, hp⟩ | hp)
    · exact ⟨k, by omega, hp⟩
    · exact ⟨i + 1, le_refl _, hp⟩

theorem forall_le_succ (P : Nat → Prop) (i : Nat) :
    (∀ k, k ≤ i + 1 → P k) ↔ (∀ k, k ≤ i → P k) ∧ P (i + 1) := by
  constructor
  · intro h; exact ⟨fun k hk => h k (by omega), h _ (le_refl _)⟩
  · rintro ⟨h, hp⟩ k hk
    by_cases h' : k ≤ i
    · exact h k h'
    · have : k = i + 1 := by omega
      subst this; exact hp

theorem toList_getElem_bang {α : Type} [Inhabited α] (s : Array α) (k : Nat) (h : k < s.size) :
    s.toList[k]! = s[k]! := by
  rw [getElem!_pos s.toList k (by simpa using h), getElem!_pos s k h]; simp

theorem forall_mem_toList_iff_idx {α : Type} [Inhabited α] (s : Array α) (P : α → Prop) :
    (∀ x ∈ s.toList, P x) ↔ ∀ k, k < s.size → P s[k]! := by
  rw [forall_mem_iff_idx]
  constructor
  · intro h k hk; have := h k (by simpa using hk); rwa [toList_getElem_bang s k hk] at this
  · intro h k hk; have hk' : k < s.size := by simpa using hk
    rw [toList_getElem_bang s k hk']; exact h k hk'

theorem exists_mem_toList_iff_idx {α : Type} [Inhabited α] (s : Array α) (P : α → Prop) :
    (∃ x ∈ s.toList, P x) ↔ ∃ k, k < s.size ∧ P s[k]! := by
  rw [exists_mem_iff_idx]
  constructor
  · rintro ⟨k, hk, hp⟩; have hk' : k < s.size := by simpa using hk
    exact ⟨k, hk', by rwa [toList_getElem_bang s k hk'] at hp⟩
  · rintro ⟨k, hk, hp⟩; exact ⟨k, by simpa using hk, by rwa [toList_getElem_bang s k hk]⟩

theorem forall_mem_array_iff_idx {α : Type} [Inhabited α] (s : Array α) (P : α → Prop) :
    (∀ x ∈ s, P x) ↔ ∀ k, k < s.size → P s[k]! := by
  have h : (∀ x ∈ s, P x) ↔ ∀ x ∈ s.toList, P x := by simp only [Array.mem_def]
  rw [h]; exact forall_mem_toList_iff_idx s P

theorem exists_mem_array_iff_idx {α : Type} [Inhabited α] (s : Array α) (P : α → Prop) :
    (∃ x ∈ s, P x) ↔ ∃ k, k < s.size ∧ P s[k]! := by
  have h : (∃ x ∈ s, P x) ↔ ∃ x ∈ s.toList, P x := by simp only [Array.mem_def]
  rw [h]; exact exists_mem_toList_iff_idx s P

theorem forall_mem_drop_iff {α : Type} [Inhabited α] (l : List α) (m : Nat) (P : α → Prop) :
    (∀ x ∈ l.drop m, P x) ↔ ∀ k, m ≤ k → k < l.length → P l[k]! := by
  constructor
  · intro h k hmk hk
    have := h (l[k]'hk) (by
      rw [List.mem_iff_getElem]; exact ⟨k - m, by simp; omega, by simp [List.getElem_drop]; congr 1; omega⟩)
    rwa [getElem!_pos l k hk]
  · intro h x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [List.length_drop] at hj
    have := h (m + j) (by omega) (by omega)
    rw [getElem!_pos l (m + j) (by omega)] at this
    simpa [List.getElem_drop] using this

theorem exists_mem_drop_iff {α : Type} [Inhabited α] (l : List α) (m : Nat) (P : α → Prop) :
    (∃ x ∈ l.drop m, P x) ↔ ∃ k, m ≤ k ∧ k < l.length ∧ P l[k]! := by
  constructor
  · rintro ⟨x, hx, hp⟩
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [List.length_drop] at hj
    refine ⟨m + j, by omega, by omega, ?_⟩
    rw [getElem!_pos l (m + j) (by omega)]
    simpa [List.getElem_drop] using hp
  · rintro ⟨k, hmk, hk, hp⟩
    refine ⟨l[k]'hk, ?_, by rwa [getElem!_pos l k hk] at hp⟩
    rw [List.mem_iff_getElem]; exact ⟨k - m, by simp; omega, by simp [List.getElem_drop]; congr 1; omega⟩

theorem forall_mem_take_iff {α : Type} [Inhabited α] (l : List α) (m : Nat) (P : α → Prop) :
    (∀ x ∈ l.take m, P x) ↔ ∀ k, k < m → k < l.length → P l[k]! := by
  constructor
  · intro h k hkm hk
    have := h (l[k]'hk) (by
      rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp⟩)
    rwa [getElem!_pos l k hk]
  · intro h x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [List.length_take] at hj
    have := h j (by omega) (by omega)
    rw [getElem!_pos l j (by omega)] at this
    simpa [List.getElem_take] using this

theorem arr_all_take_iff {α : Type} [Inhabited α] (a : Array α) (n : Nat) (p : α → Bool) :
    (a.take n).all p = true ↔ ∀ k, k < n → k < a.size → p a[k]! = true := by
  have e : (a.take n).toList = a.toList.take n := by simp
  rw [← Array.all_toList, e, List.all_eq_true, forall_mem_take_iff]
  constructor
  · intro h k hk hs; have := h k hk (by simpa using hs); rwa [Refine.toList_getElem_bang a k hs] at this
  · intro h k hk hs; have hs' : k < a.size := by simpa using hs
    rw [Refine.toList_getElem_bang a k hs']; exact h k hk hs'

theorem arr_all_drop_iff {α : Type} [Inhabited α] (a : Array α) (n : Nat) (p : α → Bool) :
    (a.drop n).all p = true ↔ ∀ k, n ≤ k → k < a.size → p a[k]! = true := by
  have e : (a.drop n).toList = a.toList.drop n := by simp
  rw [← Array.all_toList, e, List.all_eq_true, Refine.forall_mem_drop_iff]
  constructor
  · intro h k hk hs; have := h k hk (by simpa using hs); rwa [Refine.toList_getElem_bang a k hs] at this
  · intro h k hk hs; have hs' : k < a.size := by simpa using hs
    rw [Refine.toList_getElem_bang a k hs']; exact h k hk hs'

theorem sorted_arr_le (a : Array Int) (h : List.Pairwise (· ≤ ·) a.toList) :
    ∀ i k, i ≤ k → k < a.size → a[i]! ≤ a[k]! := by
  intro i k hik hk
  rcases Nat.eq_or_lt_of_le hik with rfl | hlt
  · exact le_refl _
  · have := List.pairwise_iff_getElem.mp h i k (by simpa using (by omega : i < a.size)) (by simpa using hk) hlt
    rw [getElem!_pos a i (by omega), getElem!_pos a k hk]
    simpa using this

theorem foldl_max_facts {α : Type} [LinearOrder α] (l : List α) : ∀ (m : α),
    (List.foldl max m l = m ∨ List.foldl max m l ∈ l) ∧ m ≤ List.foldl max m l ∧ ∀ x ∈ l, x ≤ List.foldl max m l := by
  induction l with
  | nil => intro m; simp
  | cons a t ih =>
    intro m
    obtain ⟨h1, h2, h3⟩ := ih (max m a)
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h | h
      · by_cases hm : m ≤ a
        · right; rw [max_eq_right hm] at h ⊢; rw [h]; simp
        · left
          have hmx : max m a = m := max_eq_left (le_of_lt (not_le.mp hm))
          rw [hmx] at h ⊢; exact h
      · right; exact List.mem_cons_of_mem a h
    · exact le_trans (le_max_left m a) h2
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right m x) h2
      · exact h3 x hx'

theorem maxlist_nat (L : List Nat) (hne : L ≠ []) :
    L.contains (L.foldl max 0) = true ∧ L.all (fun x => decide (x ≤ L.foldl max 0)) = true := by
  obtain ⟨h1, h2, h3⟩ := foldl_max_facts L 0
  constructor
  · rw [List.contains_iff_mem]
    rcases h1 with h | h
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hne
      have hx0 : x = 0 := by have := h3 x hx; omega
      rw [h, ← hx0]; exact hx
    · exact h
  · rw [List.all_eq_true]; intro x hx; simpa using h3 x hx

theorem maxlist_int (L : List Int) (hne : L ≠ []) :
    L.contains (L.foldl max (L.headD 0)) = true ∧ L.all (fun x => decide (x ≤ L.foldl max (L.headD 0))) = true := by
  obtain ⟨h1, h2, h3⟩ := foldl_max_facts L (L.headD 0)
  have hhead : L.headD 0 ∈ L := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a t => simp
  constructor
  · rw [List.contains_iff_mem]
    rcases h1 with h | h
    · rw [h]; exact hhead
    · exact h
  · rw [List.all_eq_true]; intro x hx; simpa using h3 x hx

theorem allsub_nil_mem {α : Type} (xs : List α) : ∀ (acc : List (List α)), [] ∈ acc →
    [] ∈ xs.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) acc := by
  induction xs with
  | nil => intro acc h; simpa using h
  | cons a t ih => intro acc h; exact ih _ (List.mem_append.mpr (Or.inl h))

theorem allsub_nil_mem_arr {α : Type} (xs : Array α) :
    [] ∈ (xs.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) [[]]) := by
  rw [← Array.foldl_toList]
  exact allsub_nil_mem xs.toList [[]] (by simp)

theorem allsub_rev_nil_mem {α : Type} (xs : List α) :
    [] ∈ ((xs.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) [[]]).map List.reverse) :=
  List.mem_map.mpr ⟨[], allsub_nil_mem xs [[]] (by simp), rfl⟩

theorem longest_facts {α : Type} (L : List (List α)) : ∀ (b : List α),
    (L.foldl (fun best l => if best.length < l.length then l else best) b = b ∨
      L.foldl (fun best l => if best.length < l.length then l else best) b ∈ L) ∧
    b.length ≤ (L.foldl (fun best l => if best.length < l.length then l else best) b).length ∧
    ∀ x ∈ L, x.length ≤ (L.foldl (fun best l => if best.length < l.length then l else best) b).length := by
  induction L with
  | nil => intro b; simp
  | cons a t ih =>
    intro b
    simp only [List.foldl_cons]
    by_cases hlt : b.length < a.length
    · rw [if_pos hlt]
      obtain ⟨h1, h2, h3⟩ := ih a
      refine ⟨?_, by omega, ?_⟩
      · rcases h1 with h | h
        · right; rw [h]; exact List.mem_cons_self
        · right; exact List.mem_cons_of_mem a h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h2
        · exact h3 x hx'
    · rw [if_neg hlt]
      obtain ⟨h1, h2, h3⟩ := ih b
      refine ⟨?_, h2, ?_⟩
      · rcases h1 with h | h
        · left; exact h
        · right; exact List.mem_cons_of_mem a h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · have := h2; omega
        · exact h3 x hx'

theorem longest_spec {α : Type} [BEq α] [LawfulBEq α] (L : List (List α)) (hn : [] ∈ L) :
    L.contains (L.foldl (fun best l => if best.length < l.length then l else best) []) = true ∧
    L.all (fun l => decide (l.length ≤ (L.foldl (fun best l => if best.length < l.length then l else best) []).length)) = true := by
  obtain ⟨h1, h2, h3⟩ := longest_facts L []
  constructor
  · rw [List.contains_iff_mem]
    rcases h1 with h | h
    · rw [h]; exact hn
    · exact h
  · rw [List.all_eq_true]; intro x hx; simpa using h3 x hx

theorem maxlist_int_any (L : List Int) (hne : L ≠ []) :
    L.any (fun s => s == L.foldl max (L.headD 0)) = true ∧ L.all (fun x => decide (x ≤ L.foldl max (L.headD 0))) = true := by
  obtain ⟨h1, h2⟩ := maxlist_int L hne
  refine ⟨?_, h2⟩
  rw [List.contains_iff_mem] at h1
  exact List.any_eq_true.mpr ⟨_, h1, by simp⟩

theorem maxlen_spec {α : Type} (L : List (List α)) (hn : [] ∈ L) :
    L.any (fun a => decide (a.length = (L.map List.length).foldl max 0)) = true ∧
    L.all (fun a => decide (a.length ≤ (L.map List.length).foldl max 0)) = true := by
  have hne : L.map List.length ≠ [] := List.ne_nil_of_mem (a := 0) (List.mem_map.mpr ⟨[], hn, rfl⟩)
  obtain ⟨h1, h2⟩ := maxlist_nat (L.map List.length) hne
  rw [List.contains_iff_mem, List.mem_map] at h1
  obtain ⟨a, ha, hlen⟩ := h1
  constructor
  · exact List.any_eq_true.mpr ⟨a, ha, by simpa using hlen⟩
  · rw [List.all_eq_true]; intro x hx
    have := List.all_eq_true.mp h2 x.length (List.mem_map.mpr ⟨x, hx, rfl⟩)
    simpa using this

theorem filter_pair_le {α : Type} [DecidableEq α] (l : List α) (a b : α) (hab : a ≠ b) :
    (l.filter (fun y => y = a)).length + (l.filter (fun y => y = b)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    by_cases hxa : x = a
    · have hxb : ¬ x = b := fun h => hab (hxa.symm.trans h)
      simp [List.filter_cons, hxa, hxb, hab, Ne.symm hab]; omega
    · by_cases hxb : x = b
      · simp [List.filter_cons, hxa, hxb, hab, Ne.symm hab]; omega
      · simp [List.filter_cons, hxa, hxb, hab, Ne.symm hab]; omega

theorem count_pair_le {α : Type} [DecidableEq α] (l : List α) (a b : α) (hab : a ≠ b) :
    l.count a + l.count b ≤ l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    by_cases hxa : x = a
    · have hxb : ¬ x = b := fun h => hab (hxa.symm.trans h)
      simp [List.count_cons, hxa, hxb, hab, Ne.symm hab]; omega
    · by_cases hxb : x = b
      · simp [List.count_cons, hxa, hxb, hab, Ne.symm hab]; omega
      · simp [List.count_cons, hxa, hxb, hab, Ne.symm hab]; omega

theorem find_some_of_any {α : Type} (l : List α) (p : α → Bool) (h : l.any p = true) :
    ∃ r, l.find? p = some r ∧ r ∈ l ∧ p r = true := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  have hs : (l.find? p).isSome = true := List.find?_isSome.mpr ⟨x, hx, hp⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨r, hr, List.mem_of_find?_eq_some hr, List.find?_some hr⟩

theorem find_majority {α : Type} [DecidableEq α] [Inhabited α] (xs : List α)
    (h : xs.any (fun x => decide (xs.count x > xs.length / 2)) = true) :
    ∃ r, (xs.find? (fun x => decide (xs.count x > xs.length / 2))).getD default = r ∧ xs.count r > xs.length / 2 ∧
      ∀ x ∈ xs, x ≠ r → xs.count x ≤ xs.length / 2 := by
  obtain ⟨r, hr, hmem, hp⟩ := find_some_of_any xs _ h
  refine ⟨r, by rw [hr]; rfl, of_decide_eq_true hp, ?_⟩
  intro x hx hne
  by_contra hgt
  have h1 := count_pair_le xs x r hne
  have hp' := of_decide_eq_true hp
  omega

theorem ts_inner_step (S : Nat → Nat → Int) (target : Int) (n i j jb : Nat) (ok : Bool)
    (hinv : i + 1 ≤ j ∧ j ≤ n ∧ (ok = true → i < jb ∧ jb < n ∧ S i jb = target ∧ ∀ j', i < j' → j' < jb → S i j' ≠ target) ∧
      (ok = false → ∀ j', i < j' → j' < j → S i j' ≠ target))
    (hg : j < n ∧ ok = false) :
    i + 1 ≤ j + 1 ∧ j + 1 ≤ n ∧
      ((decide (S i j = target) || ok) = true → i < (if S i j = target then j else jb) ∧ (if S i j = target then j else jb) < n ∧
        S i (if S i j = target then j else jb) = target ∧
        ∀ j', i < j' → j' < (if S i j = target then j else jb) → S i j' ≠ target) ∧
      ((decide (S i j = target) || ok) = false → ∀ j', i < j' → j' < j + 1 → S i j' ≠ target) := by
  obtain ⟨hij, hjn, hok1, hok2⟩ := hinv
  obtain ⟨hjlt, hokf⟩ := hg
  subst hokf
  by_cases hs : S i j = target
  · simp only [if_pos hs, decide_eq_true hs, Bool.true_or]
    refine ⟨by omega, by omega, fun _ => ⟨by omega, hjlt, hs, ?_⟩, fun h => by simp at h⟩
    intro j' h1 h2
    exact hok2 rfl j' h1 h2
  · simp only [if_neg hs, decide_eq_false hs, Bool.false_or]
    refine ⟨by omega, by omega, fun hok => by simp at hok, fun _ => ?_⟩
    intro j' h1 h2
    by_cases hje : j' = j
    · subst hje; exact hs
    · exact hok2 rfl j' h1 (by omega)

theorem ts_inner_exit (S : Nat → Nat → Int) (target : Int) (n i j jb : Nat) (ok : Bool)
    (hinv : i + 1 ≤ j ∧ j ≤ n ∧ (ok = true → i < jb ∧ jb < n ∧ S i jb = target ∧ ∀ j', i < j' → j' < jb → S i j' ≠ target) ∧
      (ok = false → ∀ j', i < j' → j' < j → S i j' ≠ target))
    (hn : ¬ (j < n ∧ ok = false)) :
    ((jb, ok).2 = true → i < (jb, ok).1 ∧ (jb, ok).1 < n ∧ S i (jb, ok).1 = target ∧ ∀ j', i < j' → j' < (jb, ok).1 → S i j' ≠ target) ∧
    ((jb, ok).2 = false → ∀ j', i < j' → j' < n → S i j' ≠ target) := by
  obtain ⟨hij, hjn, hok1, hok2⟩ := hinv
  refine ⟨fun h => hok1 h, fun hf => ?_⟩
  have : j = n := by
    by_contra hne
    exact hn ⟨by omega, hf⟩
  subst this
  exact hok2 hf

theorem ts_outer_step (S : Nat → Nat → Int) (target : Int) (n i a b : Nat) (found : Bool) (jr : Nat × Bool)
    (hinv : i ≤ n ∧ (found = true → a < b ∧ b < n ∧ S a b = target ∧
        (∀ i' j', i' < a → i' < j' → j' < n → S i' j' ≠ target) ∧ ∀ j', a < j' → j' < b → S a j' ≠ target) ∧
      (found = false → ∀ i' j', i' < i → i' < j' → j' < n → S i' j' ≠ target))
    (hg : i < n ∧ found = false)
    (hjr : (jr.2 = true → i < jr.1 ∧ jr.1 < n ∧ S i jr.1 = target ∧ ∀ j', i < j' → j' < jr.1 → S i j' ≠ target) ∧
      (jr.2 = false → ∀ j', i < j' → j' < n → S i j' ≠ target)) :
    i + 1 ≤ n ∧ ((jr.2 || found) = true → (if jr.2 = true then i else a) < (if jr.2 = true then jr.1 else b) ∧
        (if jr.2 = true then jr.1 else b) < n ∧
        S (if jr.2 = true then i else a) (if jr.2 = true then jr.1 else b) = target ∧
        (∀ i' j', i' < (if jr.2 = true then i else a) → i' < j' → j' < n → S i' j' ≠ target) ∧
        ∀ j', (if jr.2 = true then i else a) < j' → j' < (if jr.2 = true then jr.1 else b) →
          S (if jr.2 = true then i else a) j' ≠ target) ∧
      ((jr.2 || found) = false → ∀ i' j', i' < i + 1 → i' < j' → j' < n → S i' j' ≠ target) := by
  obtain ⟨hin, hf1, hf2⟩ := hinv
  obtain ⟨hlt, hfound⟩ := hg
  subst hfound
  obtain ⟨hj1, hj2⟩ := hjr
  have hall := hf2 rfl
  cases hb : jr.2 with
  | true =>
    have h := hj1 hb
    simp only [if_true, Bool.true_or]
    refine ⟨by omega, fun _ => ⟨h.1, h.2.1, h.2.2.1, hall, h.2.2.2⟩, fun h' => by simp at h'⟩
  | false =>
    have h := hj2 hb
    simp only [Bool.false_or, Bool.false_eq_true, if_false]
    refine ⟨by omega, fun h' => by simp at h', fun _ => ?_⟩
    intro i' j' hi' hij hjn
    by_cases hie : i' = i
    · subst hie; exact h j' hij hjn
    · exact hall i' j' (by omega) hij hjn
theorem ts_inner_init (S : Nat → Nat → Int) (target : Int) (n i : Nat) (hi : i < n) :
    i + 1 ≤ i + 1 ∧ i + 1 ≤ n ∧ ((false = true) → i < 0 ∧ 0 < n ∧ S i 0 = target ∧ ∀ j', i < j' → j' < 0 → S i j' ≠ target) ∧
      ((false = false) → ∀ j', i < j' → j' < i + 1 → S i j' ≠ target) := by
  refine ⟨le_refl _, by omega, fun h => by simp at h, fun _ j' h1 h2 => by omega⟩

theorem ts_outer_init (S : Nat → Nat → Int) (target : Int) (n : Nat) :
    0 ≤ n ∧ ((false = true) → 0 < 0 ∧ 0 < n ∧ S 0 0 = target ∧
        (∀ i' j', i' < 0 → i' < j' → j' < n → S i' j' ≠ target) ∧ ∀ j', 0 < j' → j' < 0 → S 0 j' ≠ target) ∧
      ((false = false) → ∀ i' j', i' < 0 → i' < j' → j' < n → S i' j' ≠ target) := by
  refine ⟨Nat.zero_le _, fun h => by simp at h, fun _ i' j' h1 _ _ => by omega⟩

theorem ts_lex_all (l : List Int) (target : Int) (a b : Nat) (hb : b < l.length)
    (h1 : ∀ i' j', i' < a → i' < j' → j' < l.length → l[i']! + l[j']! ≠ target)
    (h2 : ∀ j', a < j' → j' < b → l[a]! + l[j']! ≠ target) :
    ((l.take a).zipIdx.all (fun ⟨x, i'⟩ => (l.drop (i' + 1)).all (fun y => x + y ≠ target))) = true ∧
    (((l.drop (a + 1)).take (b - a - 1)).all (fun y => l[a]! + y ≠ target)) = true := by
  constructor
  · rw [List.all_eq_true]
    rintro ⟨x, i'⟩ hx
    have hx' := List.mem_zipIdx_iff_getElem?.mp hx
    simp only at hx'
    obtain ⟨hi'a, hxe⟩ : i' < a ∧ l[i']? = some x := by
      have hlt : i' < (l.take a).length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hx'; simp at hx'
      have hl : (l.take a).length = min a l.length := by simp
      refine ⟨by omega, ?_⟩
      rw [List.getElem?_take_of_lt (by omega)] at hx'
      exact hx'
    simp only [decide_eq_true_eq, List.all_eq_true]
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_drop] at hk
    have hxv : x = l[i']! := by
      have : i' < l.length := by omega
      rw [getElem!_pos l i' this]; rw [List.getElem?_eq_getElem this] at hxe; simpa using hxe.symm
    have := h1 i' (i' + 1 + k) hi'a (by omega) (by omega)
    rw [List.getElem_drop]
    rw [getElem!_pos l (i'+1+k) (by omega)] at this
    simpa [hxv] using this
  · rw [List.all_eq_true]
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_take, List.length_drop] at hk
    have := h2 (a + 1 + k) (by omega) (by omega)
    rw [getElem!_pos l (a+1+k) (by omega)] at this
    simp only [List.getElem_take, List.getElem_drop, decide_eq_true_eq]
    exact this

theorem ts_pairwise_none (l : List Int) (target : Int)
    (h : ∀ i j, i < j → j < l.length → l[i]! + l[j]! ≠ target) : List.Pairwise (· + · ≠ target) l := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  rw [getElem!_pos l i hi, getElem!_pos l j hj] at this
  exact this

-- the two-sum search's outer exit: found gives the lexicographically first pair, not found contradicts the
-- precondition (Verina basic_102; was a task-specific lemma of its derivation)
theorem ts_outer_exit (nums : Array Int) (target : Int) (hp : ¬ List.Pairwise (fun a b => a + b ≠ target) nums.toList)
    (i a b : Nat) (found : Bool)
    (hinv : i ≤ nums.size ∧ (found = true → a < b ∧ b < nums.size ∧ nums[a]! + nums[b]! = target ∧
      (∀ i' j', i' < a → i' < j' → j' < nums.size → nums[i']! + nums[j']! ≠ target) ∧
      ∀ j', a < j' → j' < b → nums[a]! + nums[j']! ≠ target) ∧
      (found = false → ∀ i' j', i' < i → i' < j' → j' < nums.size → nums[i']! + nums[j']! ≠ target))
    (hn : ¬ (i < nums.size ∧ found = false)) :
    a < b ∧ b < nums.size ∧ nums[a]! + nums[b]! = target ∧
    ((nums.toList.take a).zipIdx.all (fun ⟨x, i'⟩ => (nums.toList.drop (i' + 1)).all (fun y => x + y ≠ target))) = true ∧
    (((nums.toList.drop (a + 1)).take (b - a - 1)).all (fun y => nums[a]! + y ≠ target)) = true := by
  obtain ⟨hi, hf1, hf2⟩ := hinv
  by_cases hf : found = true
  · obtain ⟨hab, hb, hs, h1, h2⟩ := hf1 hf
    have hb' : b < nums.toList.length := by simpa using hb
    have hab' : a < nums.size := by omega
    obtain ⟨l1, l2⟩ := Refine.ts_lex_all nums.toList target a b hb'
      (fun i' j' hi' hij hj => by
        have hj' : j' < nums.size := by simpa using hj
        rw [Refine.toList_getElem_bang nums i' (by omega), Refine.toList_getElem_bang nums j' hj']
        exact h1 i' j' hi' hij hj')
      (fun j' ha hjb => by
        rw [Refine.toList_getElem_bang nums a hab', Refine.toList_getElem_bang nums j' (by omega)]
        exact h2 j' ha hjb)
    rw [Refine.toList_getElem_bang nums a hab'] at l2
    exact ⟨hab, hb, hs, l1, l2⟩
  · exfalso
    have hff : found = false := by simpa using hf
    have hin : i = nums.size := by
      by_contra hne
      exact hn ⟨by omega, hff⟩
    apply hp
    exact Refine.ts_pairwise_none nums.toList target (fun i' j' hij hj => by
      have hj' : j' < nums.size := by simpa using hj
      rw [Refine.toList_getElem_bang nums i' (by omega), Refine.toList_getElem_bang nums j' hj']
      exact hf2 hff i' j' (by omega) hij hj')

-- the converse direction, for any relation: a list that is not pairwise has a failing pair of indices a < b
theorem not_pairwise_idx {α : Type} [Inhabited α] {R : α → α → Prop} {l : List α} (h : ¬ l.Pairwise R) :
    ∃ a b, a < b ∧ b < l.length ∧ ¬ R l[a]! l[b]! := by
  rw [List.pairwise_iff_getElem] at h
  push_neg at h
  obtain ⟨a, b, ha, hb, hab, hR⟩ := h
  exact ⟨a, b, hab, hb, by rwa [getElem!_pos l a ha, getElem!_pos l b hb]⟩


-- general facts added 2026-10-27 from the prover-ceiling scoreboard (indexing a mapped range or an append, sorted
-- and duplicate-free lists): the human helper lemmas of he_009, he_005, he_034 and others are instances of these
theorem getElem_bang_map_range {α : Type} [Inhabited α] (f : Nat → α) (n i : Nat) (h : i < n) :
    ((List.range n).map f)[i]! = f i := by
  have hl : i < ((List.range n).map f).length := by simp; exact h
  rw [getElem!_pos _ i hl]
  simp

theorem getElem_bang_append {α : Type} [Inhabited α] (a b : List α) (j : Nat) :
    (a ++ b)[j]! = if j < a.length then a[j]! else b[j - a.length]! := by
  by_cases h : j < a.length
  · rw [if_pos h, getElem!_pos (a ++ b) j (by simp; omega), getElem!_pos a j h]
    simp [List.getElem_append_left h]
  · rw [if_neg h]
    by_cases h2 : j < (a ++ b).length
    · have h3 : j - a.length < b.length := by simp at h2; omega
      rw [getElem!_pos (a ++ b) j h2, getElem!_pos b (j - a.length) h3]
      simp [List.getElem_append_right (by omega : a.length ≤ j)]
    · have h3 : ¬ (j - a.length < b.length) := by simp at h2; omega
      rw [getElem!_neg (a ++ b) j h2, getElem!_neg b (j - a.length) h3]

theorem pairwise_le_nodup_lt (s : List Int) (hs : s.Pairwise (· ≤ ·)) (hn : s.Nodup) :
    ∀ i, i < s.length - 1 → s[i]! < s[i + 1]! := by
  intro i hi
  have h1 : i < s.length := by omega
  have h2 : i + 1 < s.length := by omega
  rw [getElem!_pos s i h1, getElem!_pos s (i + 1) h2]
  have hle : s[i] ≤ s[i + 1] := List.pairwise_iff_getElem.mp hs i (i + 1) h1 h2 (by omega)
  have hne : s[i] ≠ s[i + 1] := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hn).mp heq
    omega
  omega

theorem dedup_mergeSort_strict (l : List Int) :
    ∀ i, i < (l.dedup.mergeSort (fun a b => decide (a ≤ b))).length - 1 →
      (l.dedup.mergeSort (fun a b => decide (a ≤ b)))[i]! < (l.dedup.mergeSort (fun a b => decide (a ≤ b)))[i + 1]! := by
  apply pairwise_le_nodup_lt
  · have := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
      (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) l.dedup
    simpa using this
  · exact (List.mergeSort_perm l.dedup _).nodup_iff.mpr (List.nodup_dedup l)

theorem mem_dedup_mergeSort (l : List Int) (x : Int) :
    x ∈ l.dedup.mergeSort (fun a b => decide (a ≤ b)) ↔ x ∈ l := by
  rw [(List.mergeSort_perm l.dedup _).mem_iff, List.mem_dedup]


-- the maximum of a list (55 of the 281 human helper lemmas were about `foldl max`), stated so that the automation
-- can use them directly
theorem foldl_max_mem_of_mem {α : Type} [LinearOrder α] (l : List α) (m : α) (h : m ∈ l) : List.foldl max m l ∈ l := by
  rcases (foldl_max_facts l m).1 with h1 | h1
  · rw [h1]; exact h
  · exact h1

theorem le_foldl_max {α : Type} [LinearOrder α] (l : List α) (m x : α) (h : x ∈ l) : x ≤ List.foldl max m l :=
  (foldl_max_facts l m).2.2 x h

theorem start_le_foldl_max {α : Type} [LinearOrder α] (l : List α) (m : α) : m ≤ List.foldl max m l :=
  (foldl_max_facts l m).2.1

theorem getElem_bang_zero_mem_take {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : l ≠ []) : l[0]! ∈ l.take (i + 1) := by
  cases l with
  | nil => contradiction
  | cons x xs => simp

theorem getElem_bang_zero_mem_take' {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : 0 < l.length) : l[0]! ∈ l.take (i + 1) := by
  cases l with
  | nil => simp at h
  | cons x xs => simp

theorem getElem_bang_zero_mem_take_of_lt {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[0]! ∈ l.take (i + 1) := by
  cases l with
  | nil => simp at h
  | cons x xs => simp

-- indexing into a list literal / cons (he_005: `[d, x][2k+1 - len]!`)
theorem getElem_bang_cons {α : Type} [Inhabited α] (x : α) (xs : List α) (j : Nat) :
    (x :: xs)[j]! = if j = 0 then x else xs[j - 1]! := by
  cases j with
  | zero => simp
  | succ n => simp
theorem getElem_bang_nil {α : Type} [Inhabited α] (j : Nat) : ([] : List α)[j]! = default := by simp

-- sorting: mergeSort is a permutation and is ordered (8 open HumanEval tasks reduce to these)
theorem mergeSort_isPerm {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → α → Bool) :
    (l.mergeSort f).isPerm l = true := by
  rw [List.isPerm_iff]
  exact List.mergeSort_perm l f

theorem isPerm_mergeSort {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → α → Bool) :
    l.isPerm (l.mergeSort f) = true := by
  rw [List.isPerm_iff]
  exact (List.mergeSort_perm l f).symm

theorem mergeSort_sorted_by {α : Type} [Inhabited α] (l : List α) (f : α → α → Bool)
    (trans : ∀ a b c, f a b = true → f b c = true → f a c = true) (total : ∀ a b, (f a b || f b a) = true) :
    ∀ i, i < (l.mergeSort f).length - 1 → f (l.mergeSort f)[i]! (l.mergeSort f)[i + 1]! = true := by
  intro i hi
  have hs := List.pairwise_mergeSort trans total l
  have h1 : i < (l.mergeSort f).length := by omega
  have h2 : i + 1 < (l.mergeSort f).length := by omega
  rw [getElem!_pos _ i h1, getElem!_pos _ (i + 1) h2]
  exact List.pairwise_iff_getElem.mp hs i (i + 1) h1 h2 (by omega)

theorem mergeSort_le_int (l : List Int) :
    ∀ i, i < (l.mergeSort (fun a b => decide (a ≤ b))).length - 1 →
      (l.mergeSort (fun a b => decide (a ≤ b)))[i]! ≤ (l.mergeSort (fun a b => decide (a ≤ b)))[i + 1]! := by
  intro i hi
  have := mergeSort_sorted_by l (fun a b => decide (a ≤ b)) (fun a b c h1 h2 => by simp at *; omega)
    (fun a b => by simp; omega) i hi
  simpa using this

theorem mergeSort_ge_int (l : List Int) :
    ∀ i, i < (l.mergeSort (fun a b => decide (a ≥ b))).length - 1 →
      (l.mergeSort (fun a b => decide (a ≥ b)))[i]! ≥ (l.mergeSort (fun a b => decide (a ≥ b)))[i + 1]! := by
  intro i hi
  have := mergeSort_sorted_by l (fun a b => decide (a ≥ b)) (fun a b c h1 h2 => by simp at *; omega)
    (fun a b => by simp; omega) i hi
  simpa using this

theorem mergeSort_le_nat (l : List Nat) :
    ∀ i, i < (l.mergeSort (fun a b => decide (a ≤ b))).length - 1 →
      (l.mergeSort (fun a b => decide (a ≤ b)))[i]! ≤ (l.mergeSort (fun a b => decide (a ≤ b)))[i + 1]! := by
  intro i hi
  have := mergeSort_sorted_by l (fun a b => decide (a ≤ b)) (fun a b c h1 h2 => by simp at *; omega)
    (fun a b => by simp; omega) i hi
  simpa using this

theorem mergeSort_key_le {α : Type} [Inhabited α] (key : α → Int) (l : List α) :
    ∀ i, i < (l.mergeSort (fun a b => decide (key a ≤ key b))).length - 1 →
      key (l.mergeSort (fun a b => decide (key a ≤ key b)))[i]! ≤ key (l.mergeSort (fun a b => decide (key a ≤ key b)))[i + 1]! := by
  intro i hi
  have := mergeSort_sorted_by l (fun a b => decide (key a ≤ key b)) (fun a b c h1 h2 => by simp at *; omega)
    (fun a b => by simp; omega) i hi
  simpa using this

theorem mergeSort_key_le_nat {α : Type} [Inhabited α] (key : α → Nat) (l : List α) :
    ∀ i, i < (l.mergeSort (fun a b => decide (key a ≤ key b))).length - 1 →
      key (l.mergeSort (fun a b => decide (key a ≤ key b)))[i]! ≤ key (l.mergeSort (fun a b => decide (key a ≤ key b)))[i + 1]! := by
  intro i hi
  have := mergeSort_sorted_by l (fun a b => decide (key a ≤ key b)) (fun a b c h1 h2 => by simp at *; omega)
    (fun a b => by simp; omega) i hi
  simpa using this

theorem mergeSort_length' {α : Type} (l : List α) (f : α → α → Bool) : (l.mergeSort f).length = l.length :=
  List.length_mergeSort l

theorem mem_mergeSort' {α : Type} (l : List α) (f : α → α → Bool) (x : α) : x ∈ l.mergeSort f ↔ x ∈ l :=
  (List.mergeSort_perm l f).mem_iff

-- divisibility (gcd and friends) and the descending sort on Nat
theorem mod_gcd_left (a b : Nat) : a % Nat.gcd a b = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b)
theorem mod_gcd_right (a b : Nat) : b % Nat.gcd a b = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)
theorem mod_eq_zero_of_dvd' (a b : Nat) (h : a ∣ b) : b % a = 0 := Nat.mod_eq_zero_of_dvd h
theorem dvd_of_mod_eq_zero' (a b : Nat) (h : b % a = 0) : a ∣ b := Nat.dvd_of_mod_eq_zero h
theorem le_of_dvd_pos (a b : Nat) (hb : 0 < b) (h : a ∣ b) : a ≤ b := Nat.le_of_dvd hb h
theorem mergeSort_ge_nat (l : List Nat) :
    ∀ i, i < (l.mergeSort (fun a b => decide (a ≥ b))).length - 1 →
      (l.mergeSort (fun a b => decide (a ≥ b)))[i]! ≥ (l.mergeSort (fun a b => decide (a ≥ b)))[i + 1]! := by
  intro i hi
  have := mergeSort_sorted_by l (fun a b => decide (a ≥ b)) (fun a b c h1 h2 => by simp at *; omega)
    (fun a b => by simp; omega) i hi
  simpa using this

-- the minimum of a list (mirror of the foldl max family)
theorem foldl_min_facts {α : Type} [LinearOrder α] (l : List α) : ∀ (m : α),
    (List.foldl min m l = m ∨ List.foldl min m l ∈ l) ∧ List.foldl min m l ≤ m ∧ ∀ x ∈ l, List.foldl min m l ≤ x := by
  induction l with
  | nil => intro m; simp
  | cons a t ih =>
    intro m
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2, h3⟩ := ih (min m a)
    refine ⟨?_, le_trans h2 (min_le_left _ _), ?_⟩
    · rcases h1 with h | h
      · rcases min_choice m a with hm | hm
        · left; rw [h, hm]
        · right; left; rw [h, hm]
      · right; right; exact h
    · rintro x (rfl | hx)
      · exact le_trans h2 (min_le_right _ _)
      · exact h3 x hx
theorem foldl_min_mem_of_mem {α : Type} [LinearOrder α] (l : List α) (m : α) (h : m ∈ l) : List.foldl min m l ∈ l := by
  rcases (foldl_min_facts l m).1 with h1 | h1
  · rw [h1]; exact h
  · exact h1
theorem foldl_min_le {α : Type} [LinearOrder α] (l : List α) (m x : α) (h : x ∈ l) : List.foldl min m l ≤ x :=
  (foldl_min_facts l m).2.2 x h
theorem foldl_min_le_start {α : Type} [LinearOrder α] (l : List α) (m : α) : List.foldl min m l ≤ m :=
  (foldl_min_facts l m).2.1

-- every common divisor is at most the gcd
theorem le_gcd_of_mod_left (a b d : Nat) (ha : 0 < a) (hda : a % d = 0) (hdb : b % d = 0) : d ≤ Nat.gcd a b :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha) (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hda) (Nat.dvd_of_mod_eq_zero hdb))
theorem le_gcd_of_mod_right (a b d : Nat) (hb : 0 < b) (hda : a % d = 0) (hdb : b % d = 0) : d ≤ Nat.gcd a b :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a hb) (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hda) (Nat.dvd_of_mod_eq_zero hdb))

-- sorting as a permutation, in the Prop form (List.Perm)
theorem mergeSort_perm' {α : Type} (l : List α) (f : α → α → Bool) : (l.mergeSort f).Perm l := List.mergeSort_perm l f
theorem perm_mergeSort' {α : Type} (l : List α) (f : α → α → Bool) : l.Perm (l.mergeSort f) := (List.mergeSort_perm l f).symm
theorem filter_mergeSort_perm {α : Type} (l : List α) (f : α → α → Bool) (p : α → Bool) :
    ((l.filter p).mergeSort f).Perm (l.filter p) := List.mergeSort_perm _ f

-- counting loops: one more element of the range / prefix
theorem length_filter_range_succ (p : Nat → Bool) (i : Nat) :
    ((List.range (i + 1)).filter p).length = ((List.range i).filter p).length + (if p i = true then 1 else 0) := by
  rw [List.range_succ, List.filter_append]
  by_cases h : p i = true <;> simp [h]
theorem count_take_succ {α : Type} [BEq α] [Inhabited α] (l : List α) (x : α) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).count x = (l.take i).count x + (if l[i]! == x then 1 else 0) := by
  rw [take_succ_bang l i h, List.count_append]
  by_cases hx : (l[i]! == x) = true <;> simp [List.count_singleton, hx]
theorem countP_take_succ {α : Type} [Inhabited α] (l : List α) (p : α → Bool) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).countP p = (l.take i).countP p + (if p l[i]! then 1 else 0) := by
  rw [take_succ_bang l i h, List.countP_append]
  by_cases hp : p l[i]! = true <;> simp [hp]

-- one more element of a prefix, for any list (no bound needed): builder loops over `take i`
theorem take_succ_getElem? {α : Type} (l : List α) (i : Nat) : l.take (i + 1) = l.take i ++ l[i]?.toList := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih => cases i with
    | zero => simp
    | succ n => simp [List.take_succ_cons, ih]

-- sortedness in the List.Pairwise form (14 open Verina tasks state it this way)
theorem pairwise_mergeSort_le_int (l : List Int) : List.Pairwise (fun a b => a ≤ b) (l.mergeSort (fun a b => decide (a ≤ b))) := by
  have := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b)) (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
  simpa using this
theorem pairwise_mergeSort_le_nat (l : List Nat) : List.Pairwise (fun a b => a ≤ b) (l.mergeSort (fun a b => decide (a ≤ b))) := by
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b)) (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
  simpa using this
theorem pairwise_mergeSort_ge_int (l : List Int) : List.Pairwise (fun a b => a ≥ b) (l.mergeSort (fun a b => decide (a ≥ b))) := by
  have := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≥ b)) (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
  simpa using this
theorem pairwise_mergeSort_ge_nat (l : List Nat) : List.Pairwise (fun a b => a ≥ b) (l.mergeSort (fun a b => decide (a ≥ b))) := by
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≥ b)) (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
  simpa using this
theorem pairwise_mergeSort_key_le {α : Type} (key : α → Int) (l : List α) :
    List.Pairwise (fun a b => key a ≤ key b) (l.mergeSort (fun a b => decide (key a ≤ key b))) := by
  have := List.pairwise_mergeSort (le := fun a b : α => decide (key a ≤ key b)) (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
  simpa using this
-- stability: sorting by a key keeps the order of the elements with equal keys (he_145's "ties keep their original order")
theorem filter_mergeSort_key {α β : Type} [LinearOrder β] (key : α → β) (l : List α) (x : α) :
    List.filter (fun y => key y == key x) (l.mergeSort fun a b => decide (key a ≤ key b)) =
      List.filter (fun y => key y == key x) l := by
  have trans : ∀ a b c : α, decide (key a ≤ key b) = true → decide (key b ≤ key c) = true →
      decide (key a ≤ key c) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; exact le_trans h1 h2
  have total : ∀ a b : α, (decide (key a ≤ key b) || decide (key b ≤ key a)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
  have hc : (l.filter fun y => key y == key x).Pairwise (fun a b => decide (key a ≤ key b) = true) := by
    apply List.Pairwise.imp_of_mem (R := fun _ _ => True) _ (List.pairwise_of_forall (by simp))
    intro a b ha hb _
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    simp [ha.2, hb.2]
  have sub := List.sublist_mergeSort trans total hc (List.filter_sublist (l := l))
  have sub' := sub.filter (fun y => key y == key x)
  rw [List.filter_filter] at sub'
  simp only [Bool.and_self] at sub'
  symm
  apply sub'.eq_of_length
  exact ((List.mergeSort_perm l _).filter _).length_eq.symm
-- the same for keys in `Int` / `Nat`: a goal's `decide (key a ≤ key b)` uses the type's own `Decidable` instance, which the
-- general statement (over `LinearOrder`) does not match syntactically (he_145)
theorem filter_mergeSort_key_int {α : Type} (key : α → Int) (l : List α) (x : α) :
    List.filter (fun y => key y == key x) (l.mergeSort fun a b => decide (key a ≤ key b)) =
      List.filter (fun y => key y == key x) l := by
  have := filter_mergeSort_key key l x
  convert this using 3 <;> rw [Bool.eq_iff_iff] <;> simp
theorem filter_mergeSort_key_nat {α : Type} (key : α → Nat) (l : List α) (x : α) :
    List.filter (fun y => key y == key x) (l.mergeSort fun a b => decide (key a ≤ key b)) =
      List.filter (fun y => key y == key x) l := by
  have := filter_mergeSort_key key l x
  convert this using 3 <;> rw [Bool.eq_iff_iff] <;> simp
-- the digits `Nat.toDigits b n` writes (2 ≤ b ≤ 10) are decimal digit characters below `b` (he_044)
theorem digitChar_toNat (d : Nat) (h : d < 10) : (Nat.digitChar d).toNat = 48 + d := by
  interval_cases d <;> rfl
theorem mem_toDigits_lt (b n : Nat) (hb : 1 < b) (hb10 : b ≤ 10) (c : Char) (hc : c ∈ Nat.toDigits b n) :
    c.toNat - 48 < b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if hb] at hc
    split at hc
    · simp at hc; subst hc; rw [digitChar_toNat n (by omega)]; omega
    · simp at hc
      rcases hc with hc | hc
      · exact ih (n / b) (Nat.div_lt_self (by omega) hb) hc
      · subst hc
        rw [digitChar_toNat _ (by have := Nat.mod_lt n (by omega : b > 0); omega)]
        have := Nat.mod_lt n (by omega : b > 0); omega
theorem toDigits_all_digit (b n : Nat) (hb : 1 < b) (hb10 : b ≤ 10) :
    ((Nat.toDigits b n).all fun c => c.isDigit && decide (c.toNat - '0'.toNat < b)) = true := by
  rw [List.all_eq_true]; intro c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.isDigit_of_mem_toDigits (by omega) hb10 hc, mem_toDigits_lt b n hb hb10 c hc⟩
-- the same by index: the form the simp set turns `List.all` into
theorem toDigits_idx_digit (b n : Nat) (hb : 1 < b) (hb10 : b ≤ 10) : ∀ (k : Nat) (h : k < (Nat.toDigits b n).length),
    (Nat.toDigits b n)[k].isDigit = true ∧ (Nat.toDigits b n)[k].toNat - 48 < b := fun _ h =>
  ⟨Nat.isDigit_of_mem_toDigits (by omega) hb10 (List.getElem_mem h), mem_toDigits_lt b n hb hb10 _ (List.getElem_mem h)⟩
-- reading the digits back (most significant first) gives the number; for `n > 0` the first digit is not `'0'` (he_044)
theorem foldl_toDigits (b n : Nat) (hb : 1 < b) (hb10 : b ≤ 10) :
    (Nat.toDigits b n).foldl (fun acc c => acc * b + (c.toNat - '0'.toNat)) 0 = n := by
  have h := Nat.ofDigitChars_toDigits (n := n) hb hb10
  rw [Nat.ofDigitChars_eq_foldl] at h
  have e : (fun acc c => acc * b + (c.toNat - '0'.toNat)) = (fun sofar (c : Char) => b * sofar + (c.toNat - '0'.toNat)) := by
    funext a c; rw [Nat.mul_comm]
  rw [e]; exact h
theorem foldl_toDigits' (b n : Nat) (hb : 1 < b) (hb10 : b ≤ 10) :
    (Nat.toDigits b n).foldl (fun acc c => acc * b + (c.toNat - 48)) 0 = n :=
  foldl_toDigits b n hb hb10
theorem toDigits_head_ne_zero (b n : Nat) (hb : 1 < b) (hb10 : b ≤ 10) (hn : 0 < n) : (Nat.toDigits b n).head! ≠ '0' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if hb]
    split
    · have : n < 10 := by omega
      simp only [List.head!_cons]
      interval_cases n <;> decide
    · have hq : 0 < n / b := Nat.div_pos (by omega) (by omega)
      obtain ⟨c, cs, h⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := n / b) (b := b))
      have ih' := ih (n / b) (Nat.div_lt_self (by omega) hb) hq
      rw [h] at ih' ⊢
      simpa using ih'
-- the same by index (the simp set writes `l.head!` as `l[0]!`)
theorem toDigits_getElem_zero_ne_zero (b n : Nat) (hb : 1 < b) (hb10 : b ≤ 10) (hn : 0 < n) :
    ¬ (Nat.toDigits b n)[0]! = '0' := by
  have := toDigits_head_ne_zero b n hb hb10 hn
  rwa [head_bang_eq _ Nat.toDigits_ne_nil] at this
-- trial division: the least divisor `d ≥ 2` of `n` is prime; what is left, `n / d`, has no smaller divisor either, and is 1
-- or at least `d` (he_025; he_059)
theorem prime_of_min_divisor (d n : Nat) (hd : 2 ≤ d) (hdvd : n % d = 0) (hmin : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) :
    Nat.Prime d := by
  refine Nat.prime_def.mpr ⟨hd, fun m hm => ?_⟩
  by_contra h
  push_neg at h
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
  have hle : m ≤ d := Nat.le_of_dvd (by omega) hm
  exact hmin m (by omega) (by omega) (Nat.dvd_trans hm (Nat.dvd_of_mod_eq_zero hdvd))
theorem not_dvd_div_of_not_dvd (k d n : Nat) (hdvd : n % d = 0) (h : ¬ k ∣ n) : ¬ k ∣ n / d :=
  fun hk => h (Nat.dvd_trans hk (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hdvd)))
theorem div_one_or_ge_of_min_divisor (d n : Nat) (hd : 2 ≤ d) (hn : 0 < n) (hdvd : n % d = 0)
    (hmin : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) : n / d = 1 ∨ d ≤ n / d := by
  have hq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hdvd)) (by omega)
  by_cases h1 : n / d = 1
  · exact Or.inl h1
  · right
    by_contra hlt
    exact hmin (n / d) (by omega) (by omega) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hdvd))
-- a list sorted by index stays sorted after appending an element at least as large as every member
theorem sorted_append_ge {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (d : α)
    (hs : ∀ i, i < l.length - 1 → l[i]! ≤ l[i + 1]!) (hd : ∀ p ∈ l, p ≤ d) :
    ∀ i, i < (l ++ [d]).length - 1 → (l ++ [d])[i]! ≤ (l ++ [d])[i + 1]! := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  have hi1 : i < l.length := by omega
  rw [getElem!_pos (l ++ [d]) i (by simp; omega), getElem!_pos (l ++ [d]) (i + 1) (by simp; omega),
    List.getElem_append_left hi1]
  by_cases h : i + 1 < l.length
  · rw [List.getElem_append_left h]
    have := hs i (by omega)
    rwa [getElem!_pos l i hi1, getElem!_pos l (i + 1) h] at this
  · have e : i + 1 = l.length := by omega
    simp only [e, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact hd _ (List.getElem_mem hi1)
-- lists of characters turned into strings and back (`String.mk` is deprecated, and the simp set has no rule for the round
-- trip under `map`: he_001)
theorem map_toList_mk (l : List (List Char)) : (l.map String.mk).map String.toList = l := by
  induction l <;> simp_all [string_toList_mk]
theorem map_comp_toList_mk (l : List (List Char)) : l.map (String.toList ∘ String.mk) = l := by
  induction l <;> simp_all [string_toList_mk]
-- counting two symbols: equal counts in every part give equal counts in the whole; a list whose every non-empty prefix
-- has more `a`s than `b`s but equal totals is empty; so splitting a balanced list into balanced groups leaves no rest
-- (he_001: bracket groups)
theorem count_flatten_eq {α : Type} [BEq α] (a b : α) (G : List (List α)) (h : ∀ g ∈ G, g.count a = g.count b) :
    G.flatten.count a = G.flatten.count b := by
  induction G with
  | nil => simp
  | cons g G ih =>
    simp only [List.flatten_cons, List.count_append]
    rw [h g List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem g hx))]
theorem rest_nil_of_counts {α : Type} [BEq α] (a b : α) (c : List α) (heq : c.count a = c.count b)
    (hlt : ∀ k, 0 < k → k ≤ c.length → (c.take k).count b < (c.take k).count a) : c = [] := by
  by_contra h
  have := hlt c.length (List.length_pos_iff.mpr h) (Nat.le_refl _)
  rw [List.take_length] at this
  omega
-- (the prefix condition first: matched against a hypothesis by `apply`, it fixes `a`, `b` and `c` for the others)
theorem flatten_eq_of_balanced {α : Type} [BEq α] (a b : α) (G : List (List α)) (c L : List α)
    (hc : ∀ k, 0 < k → k ≤ c.length → (c.take k).count b < (c.take k).count a)
    (h : G.flatten ++ c = L) (hL : L.count a = L.count b) (hG : ∀ g ∈ G, g.count a = g.count b) : G.flatten = L := by
  have hf := count_flatten_eq a b G hG
  have hca : c.count a = c.count b := by
    rw [← h, List.count_append, List.count_append] at hL
    omega
  rw [rest_nil_of_counts a b c hca hc, List.append_nil] at h
  exact h
-- closing a group: if every non-empty prefix of `cur` has more `a`s than `b`s and `cur ++ [x]` has equal counts, then
-- `cur ++ [x]` is balanced (no prefix has more `b`s; equal counts) and no proper non-empty prefix of it is (he_001)
theorem closed_group_balanced {α : Type} [BEq α] (a b x : α) (cur : List α)
    (hc : ∀ k, 0 < k → k ≤ cur.length → (cur.take k).count b < (cur.take k).count a)
    (heq : (cur ++ [x]).count a = (cur ++ [x]).count b) :
    (∀ k, k ≤ (cur ++ [x]).length → ((cur ++ [x]).take k).count b ≤ ((cur ++ [x]).take k).count a) ∧
      (cur ++ [x]).count a = (cur ++ [x]).count b := by
  refine ⟨fun k hk => ?_, heq⟩
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hk' : k ≤ cur.length
  · rw [List.take_append_of_le_length hk']
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · exact Nat.le_of_lt (hc k hpos hk')
  · have e : k = cur.length + 1 := by omega
    subst e
    rw [List.take_of_length_le (by simp)]
    omega
-- its first half alone (a goal split at `∧` asks for the halves separately)
theorem closed_group_prefix {α : Type} [BEq α] (a b x : α) (cur : List α)
    (hc : ∀ k, 0 < k → k ≤ cur.length → (cur.take k).count b < (cur.take k).count a)
    (heq : (cur ++ [x]).count a = (cur ++ [x]).count b) :
    ∀ k, k ≤ (cur ++ [x]).length → ((cur ++ [x]).take k).count b ≤ ((cur ++ [x]).take k).count a :=
  (closed_group_balanced a b x cur hc heq).1
theorem closed_group_minimal {α : Type} [BEq α] (a b x : α) (cur : List α)
    (hc : ∀ k, 0 < k → k ≤ cur.length → (cur.take k).count b < (cur.take k).count a) :
    ∀ k < (cur ++ [x]).length, 0 < k →
      ¬((∀ j, j ≤ ((cur ++ [x]).take k).length →
          (((cur ++ [x]).take k).take j).count b ≤ (((cur ++ [x]).take k).take j).count a) ∧
        ((cur ++ [x]).take k).count a = ((cur ++ [x]).take k).count b) := by
  intro k hk hpos ⟨_, h⟩
  simp only [List.length_append, List.length_singleton] at hk
  rw [List.take_append_of_le_length (by omega)] at h
  have := hc k hpos (by omega)
  omega
-- extending an open group: the next symbol `L[i]` keeps every non-empty prefix of `cur ++ [L[i]]` strictly open when the
-- whole of `cur ++ [L[i]]` is not balanced (the prefix `L.take (i + 1)` = closed groups ++ `cur ++ [L[i]]` has no more
-- `b`s than `a`s, and the closed groups have equal counts) (he_001)
theorem open_group_extend {α : Type} [BEq α] [Inhabited α] (a b : α) (G : List (List α)) (cur L : List α) (i : Nat)
    (hc : ∀ k, 0 < k → k ≤ cur.length → (cur.take k).count b < (cur.take k).count a)
    (hflat : G.flatten ++ cur = L.take i) (hi : i < L.length)
    (hne : ¬ (cur ++ [L[i]!]).count a = (cur ++ [L[i]!]).count b)
    (hpre : ∀ k, k ≤ L.length → (L.take k).count b ≤ (L.take k).count a)
    (hG : ∀ g ∈ G, g.count a = g.count b) :
    ∀ k, 0 < k → k ≤ (cur ++ [L[i]!]).length → ((cur ++ [L[i]!]).take k).count b < ((cur ++ [L[i]!]).take k).count a := by
  intro k hk0 hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hk' : k ≤ cur.length
  · rw [List.take_append_of_le_length hk']
    exact hc k hk0 hk'
  · have e : k = cur.length + 1 := by omega
    subst e
    rw [List.take_of_length_le (by simp)]
    have hp := hpre (i + 1) (by omega)
    rw [take_succ_bang L i hi, ← hflat, List.append_assoc] at hp
    simp only [List.count_append] at hp hne ⊢
    have hf := count_flatten_eq a b G hG
    omega
-- the same for one prefix length `k` (a goal whose `∀ k` is already introduced)
theorem open_group_extend_at {α : Type} [BEq α] [Inhabited α] (a b : α) (G : List (List α)) (cur L : List α) (i k : Nat)
    (hc : ∀ k, 0 < k → k ≤ cur.length → (cur.take k).count b < (cur.take k).count a)
    (hflat : G.flatten ++ cur = L.take i) (hi : i < L.length)
    (hne : ¬ (cur ++ [L[i]!]).count a = (cur ++ [L[i]!]).count b)
    (hpre : ∀ k, k ≤ L.length → (L.take k).count b ≤ (L.take k).count a)
    (hG : ∀ g ∈ G, g.count a = g.count b) (hk0 : 0 < k) (hk : k ≤ (cur ++ [L[i]!]).length) :
    ((cur ++ [L[i]!]).take k).count b < ((cur ++ [L[i]!]).take k).count a :=
  open_group_extend a b G cur L i hc hflat hi hne hpre hG k hk0 hk
-- the positions `i % m = 0` below `n` (m = 2, 3) are `m * k` for `k < (n + m - 1) / m`
theorem filter_range_mod2 (n : Nat) :
    (List.range n).filter (fun i => decide (i % 2 = 0)) = (List.range ((n + 1) / 2)).map (fun k => 2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n % 2 = 0
    · have e : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      rw [e, List.range_succ, List.map_append]
      simp [h]; omega
    · have e : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      rw [e]; simp [h]
theorem filter_range_mod3 (n : Nat) :
    (List.range n).filter (fun i => decide (i % 3 = 0)) = (List.range ((n + 2) / 3)).map (fun k => 3 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n % 3 = 0
    · have e : (n + 1 + 2) / 3 = (n + 2) / 3 + 1 := by omega
      rw [e, List.range_succ, List.map_append]
      simp [h]; omega
    · have e : (n + 1 + 2) / 3 = (n + 2) / 3 := by omega
      rw [e]; simp [h]
-- writing `s` into the positions `i % m = 0` and reading those positions back gives `s` (he_033, he_037: sort every
-- third / every second element in place)
theorem gather_scatter2 (l s : List Int)
    (hs : s.length = ((List.range l.length).filter (fun i => decide (i % 2 = 0))).length) :
    ((List.range l.length).filter (fun i => decide (i % 2 = 0))).map
      (fun i => ((List.range l.length).map (fun i => if i % 2 = 0 then s[i / 2]! else l[i]!))[i]!) = s := by
  rw [filter_range_mod2] at hs ⊢
  simp only [List.length_map, List.length_range] at hs
  apply List.ext_getElem (by simp [hs])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hk : 2 * k < l.length := by simp at h1; omega
  rw [getElem!_pos _ _ (by simpa using hk)]
  simp [Nat.mul_mod_right, List.getElem?_eq_getElem h2]
theorem gather_scatter3 (l s : List Int)
    (hs : s.length = ((List.range l.length).filter (fun i => decide (i % 3 = 0))).length) :
    ((List.range l.length).filter (fun i => decide (i % 3 = 0))).map
      (fun i => ((List.range l.length).map (fun i => if i % 3 = 0 then s[i / 3]! else l[i]!))[i]!) = s := by
  rw [filter_range_mod3] at hs ⊢
  simp only [List.length_map, List.length_range] at hs
  apply List.ext_getElem (by simp [hs])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hk : 3 * k < l.length := by simp at h1; omega
  rw [getElem!_pos _ _ (by simpa using hk)]
  simp [Nat.mul_mod_right, List.getElem?_eq_getElem h2]
-- sortedness by index with the bound as a hypothesis (`apply` leaves `i < l.length - 1`, which `simp_all` then sees in
-- whatever form the simplifier gave the length)
theorem mergeSort_le_int' (l : List Int) (i : Nat) (hi : i < l.length - 1) :
    (l.mergeSort (fun a b => decide (a ≤ b)))[i]! ≤ (l.mergeSort (fun a b => decide (a ≤ b)))[i + 1]! :=
  mergeSort_le_int l i (by simpa using hi)
theorem mergeSort_le_nat' (l : List Nat) (i : Nat) (hi : i < l.length - 1) :
    (l.mergeSort (fun a b => decide (a ≤ b)))[i]! ≤ (l.mergeSort (fun a b => decide (a ≤ b)))[i + 1]! :=
  mergeSort_le_nat l i (by simpa using hi)

-- a fold whose step keeps the larger (smaller) of two values, written as an `if`, is a fold of `max` (`min`): rewritten
-- by `simp only` with these (the full simp set would first turn `a ≥ b` into `b ≤ a`), the `max` facts apply
-- (o3-mini's he_035, verina_advanced_40: `foldl (fun a b => if a ≥ b then a else b) l.head! l`)
theorem ite_ge_eq_max {α : Type} [LinearOrder α] (a b : α) : (if a ≥ b then a else b) = max a b := by
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_lt (not_le.mp h))).symm
theorem ite_gt_eq_max {α : Type} [LinearOrder α] (a b : α) : (if a > b then a else b) = max a b := by
  split_ifs with h
  · exact (max_eq_left (le_of_lt h)).symm
  · exact (max_eq_right (not_lt.mp h)).symm
theorem ite_le_eq_max {α : Type} [LinearOrder α] (a b : α) : (if a ≤ b then b else a) = max a b := by
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_lt (not_le.mp h))).symm
theorem ite_lt_eq_max {α : Type} [LinearOrder α] (a b : α) : (if a < b then b else a) = max a b := by
  split_ifs with h
  · exact (max_eq_right (le_of_lt h)).symm
  · exact (max_eq_left (not_lt.mp h)).symm
theorem ite_le_eq_min {α : Type} [LinearOrder α] (a b : α) : (if a ≤ b then a else b) = min a b := by
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_lt (not_le.mp h))).symm
theorem ite_lt_eq_min {α : Type} [LinearOrder α] (a b : α) : (if a < b then a else b) = min a b := by
  split_ifs with h
  · exact (min_eq_left (le_of_lt h)).symm
  · exact (min_eq_right (not_lt.mp h)).symm
theorem ite_ge_eq_min {α : Type} [LinearOrder α] (a b : α) : (if a ≥ b then b else a) = min a b := by
  split_ifs with h
  · exact (min_eq_right h).symm
  · exact (min_eq_left (le_of_lt (not_le.mp h))).symm
theorem ite_gt_eq_min {α : Type} [LinearOrder α] (a b : α) : (if a > b then b else a) = min a b := by
  split_ifs with h
  · exact (min_eq_right (le_of_lt h)).symm
  · exact (min_eq_left (not_lt.mp h)).symm

theorem foldr_max_facts {α : Type} [LinearOrder α] (l : List α) : ∀ (m : α),
    (List.foldr max m l = m ∨ List.foldr max m l ∈ l) ∧ m ≤ List.foldr max m l ∧ ∀ x ∈ l, x ≤ List.foldr max m l := by
  induction l with
  | nil => intro m; simp
  | cons a t ih =>
    intro m
    obtain ⟨h1, h2, h3⟩ := ih m
    simp only [List.foldr_cons, List.mem_cons]
    refine ⟨?_, le_trans h2 (le_max_right _ _), ?_⟩
    · rcases le_total a (List.foldr max m t) with h | h
      · rw [max_eq_right h]; rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rw [max_eq_left h]; exact Or.inr (Or.inl rfl)
    · intro x hx
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (h3 x hx) (le_max_right _ _)

theorem foldr_min_facts {α : Type} [LinearOrder α] (l : List α) : ∀ (m : α),
    (List.foldr min m l = m ∨ List.foldr min m l ∈ l) ∧ List.foldr min m l ≤ m ∧ ∀ x ∈ l, List.foldr min m l ≤ x := by
  induction l with
  | nil => intro m; simp
  | cons a t ih =>
    intro m
    obtain ⟨h1, h2, h3⟩ := ih m
    simp only [List.foldr_cons, List.mem_cons]
    refine ⟨?_, le_trans (min_le_right _ _) h2, ?_⟩
    · rcases le_total a (List.foldr min m t) with h | h
      · rw [min_eq_left h]; exact Or.inr (Or.inl rfl)
      · rw [min_eq_right h]; rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
    · intro x hx
      rcases hx with rfl | hx
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (h3 x hx)

-- started at the list's first element, the fold's result is a member of the list
theorem foldl_max_head_mem {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (h : l ≠ []) : List.foldl max l.head! l ∈ l := by
  cases l with
  | nil => contradiction
  | cons a t => exact foldl_max_mem_of_mem _ _ (by simp)
theorem foldl_min_head_mem {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (h : l ≠ []) : List.foldl min l.head! l ∈ l := by
  cases l with
  | nil => contradiction
  | cons a t => exact foldl_min_mem_of_mem _ _ (by simp)
theorem foldr_max_head_mem {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (h : l ≠ []) : List.foldr max l.head! l ∈ l := by
  cases l with
  | nil => contradiction
  | cons a t =>
    rcases (foldr_max_facts (a :: t) (a :: t).head!).1 with h1 | h1
    · rw [h1]; simp
    · exact h1
theorem foldr_min_head_mem {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (h : l ≠ []) : List.foldr min l.head! l ∈ l := by
  cases l with
  | nil => contradiction
  | cons a t =>
    rcases (foldr_min_facts (a :: t) (a :: t).head!).1 with h1 | h1
    · rw [h1]; simp
    · exact h1
theorem le_foldr_max {α : Type} [LinearOrder α] (l : List α) (m x : α) (h : x ∈ l) : x ≤ List.foldr max m l :=
  (foldr_max_facts l m).2.2 x h
theorem foldr_min_le {α : Type} [LinearOrder α] (l : List α) (m x : α) (h : x ∈ l) : List.foldr min m l ≤ x :=
  (foldr_min_facts l m).2.2 x h

-- `List.foldl Int.add 0 l` is the sum (o3-mini's he_121)
theorem foldl_int_add (l : List Int) (a : Int) : List.foldl Int.add a l = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, List.sum_cons]
    rw [ih]
    show a + x + t.sum = a + (x + t.sum)
    omega

-- every element equal to the first: all pairs equal (verina_basic_41's exit `∀ j < a.size, a[j]! = a[0]!`)
theorem pairwise_eq_of_all_eq_head {α : Type} [Inhabited α] (l : List α) (h : ∀ k, k < l.length → l[k]! = l[0]!) :
    List.Pairwise (· = ·) l := by
  apply List.pairwise_of_forall_mem_list
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := (mem_iff_idx l x).mp hx
  obtain ⟨j, hj, rfl⟩ := (mem_iff_idx l y).mp hy
  rw [h i hi, h j hj]
theorem pairwise_eq_of_all_eq_head_arr {α : Type} [Inhabited α] (a : Array α) (h : ∀ k, k < a.size → a[k]! = a[0]!) :
    List.Pairwise (· = ·) a.toList := by
  apply List.pairwise_of_forall_mem_list
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := (mem_iff_idx a.toList x).mp hx
  obtain ⟨j, hj, rfl⟩ := (mem_iff_idx a.toList y).mp hy
  have hi' : i < a.size := by simpa using hi
  have hj' : j < a.size := by simpa using hj
  rw [toList_getElem_bang a i hi', toList_getElem_bang a j hj', h i hi', h j hj']
-- the exit of a scan "ok iff every element so far equals the first": ok gives all pairs equal, not ok an element that
-- differs from the first (verina_basic_38; its strict gold had passed only by `exact?`/`grind +suggestions` search)
theorem allsame_exit {α : Type} [Inhabited α] [DecidableEq α] (l : List α) (ok : Bool) (i : Nat) (hi : i ≤ l.length)
    (hg : ¬ i < l.length) (h : ok = true ↔ ∀ k, k < i → l[k]! = l[0]!) :
    (ok = true → List.Pairwise (· = ·) l) ∧ (¬ ok = true → l ≠ [] ∧ l.any (fun x => decide (x ≠ l[0]!)) = true) := by
  have hn : i = l.length := by omega
  subst hn
  refine ⟨fun h' => pairwise_eq_of_all_eq_head _ (h.mp h'), fun h' => ?_⟩
  have hn : ¬ ∀ k, k < l.length → l[k]! = l[0]! := fun h'' => h' (h.mpr h'')
  push_neg at hn
  obtain ⟨k, hk, hne⟩ := hn
  refine ⟨fun h0 => by simp [h0] at hk, ?_⟩
  rw [List.any_eq_true]
  exact ⟨l[k]!, by rw [getElem!_pos _ k hk]; exact List.getElem_mem hk, by simpa using hne⟩

-- the search for a square root went past it (verina_basic_48's exit: `∀ j < i, j * j ≠ n`, `¬ i * i ≤ n`)
theorem not_exists_sq_of_bounds (n i : Nat) (h1 : ∀ j, j < i → j * j ≠ n) (h2 : n < i * i) : ¬ ∃ k, k * k = n := by
  rintro ⟨k, hk⟩
  by_cases hki : k < i
  · exact h1 k hki hk
  · have : i * i ≤ k * k := Nat.mul_self_le_mul_self (by omega)
    omega
theorem sq_search_exit (n i : Nat) (h1 : ∀ j, j < i → j * j ≠ n) (h2 : n < i * i) : (i * i = n ↔ ∃ k, k * k = n) := by
  constructor
  · intro h; omega
  · intro h; exact absurd h (not_exists_sq_of_bounds n i h1 h2)
theorem exists_sq_iff_of_bounds (n r : Nat) (h1 : r * r ≤ n) (h2 : n < (r + 1) * (r + 1)) :
    (∃ i, i * i = n) ↔ r * r = n := by
  constructor
  · rintro ⟨i, hi⟩
    rcases lt_trichotomy i r with hlt | heq | hgt
    · exfalso; nlinarith
    · subst heq; exact hi
    · exfalso; nlinarith
  · intro h; exact ⟨r, h⟩

-- a sorted array: the prefix up to an element below `key` is below `key`, the suffix from one at least `key` is at least
-- `key` (verina_basic_51's binary search)
theorem sorted_take_succ_all_lt (a : Array Int) (key : Int) (m : Nat) (hm : m < a.size)
    (hs : List.Pairwise (· ≤ ·) a.toList) (h : a[m] < key) : ((a.take (m + 1)).all fun x => decide (x < key)) = true := by
  rw [arr_all_take_iff]
  intro k hk hks
  have := sorted_arr_le a hs k m (by omega) hm
  rw [getElem!_pos a m hm] at this
  simp only [decide_eq_true_eq]; omega
theorem sorted_drop_all_ge (a : Array Int) (key : Int) (m : Nat) (hm : m < a.size)
    (hs : List.Pairwise (· ≤ ·) a.toList) (h : key ≤ a[m]) : ((a.drop m).all fun x => decide (x ≥ key)) = true := by
  rw [arr_all_drop_iff]
  intro k hk hks
  have := sorted_arr_le a hs m k hk hks
  rw [getElem!_pos a m hm] at this
  simp only [decide_eq_true_eq]; omega

-- keeping the elements a test accepts by pushing them onto an array is `filter` (verina_basic_34)
theorem foldl_push_filter {α : Type} (p : α → Bool) (l : List α) (init : Array α) :
    (List.foldl (fun acc x => if p x = true then acc.push x else acc) init l).toList = init.toList ++ l.filter p := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, List.filter_cons]
    split <;> simp_all
theorem arr_foldl_push_filter {α : Type} (p : α → Bool) (a : Array α) :
    (Array.foldl (fun acc x => if p x = true then acc.push x else acc) #[] a).toList = a.toList.filter p := by
  rw [← Array.foldl_toList, foldl_push_filter]; simp
-- `filter` keeps the order of what it keeps
theorem idxOf_filter_le {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (l : List α) (x y : α) (hx : p x = true)
    (h : l.idxOf x ≤ l.idxOf y) : (l.filter p).idxOf x ≤ (l.filter p).idxOf y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax; simp [List.filter_cons, hx, List.idxOf_cons]
    · by_cases hay : a = y
      · subst hay; simp [List.idxOf_cons, beq_iff_eq, hax] at h
      · have h' : t.idxOf x ≤ t.idxOf y := by simp [List.idxOf_cons, beq_iff_eq, hax, hay] at h; omega
        cases hpa : p a <;> simp [List.filter_cons, hpa, List.idxOf_cons, beq_iff_eq, hax, hay, ih h']

-- moving the copies of `a` to the end (verina_basic_35)
theorem idxOf_append_not_mem {α : Type} [BEq α] [LawfulBEq α] (a : α) (l₁ l₂ : List α) (h : a ∉ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp
  | cons b t ih =>
    simp only [List.mem_cons, not_or] at h
    have hb : (b == a) = false := by simpa [beq_iff_eq] using Ne.symm h.1
    simp [List.idxOf_cons, hb, ih h.2]; omega
theorem idxOf_filter_ne_append {α : Type} [DecidableEq α] (a : α) (l : List α) :
    (l.filter (fun x => !decide (x = a)) ++ l.filter (fun x => decide (x = a))).idxOf a =
      (l.filter (fun x => !decide (x = a))).length := by
  rw [idxOf_append_not_mem _ _ _ (by simp)]
  cases h : l.filter (fun x => decide (x = a)) with
  | nil => simp
  | cons b t =>
    have hb : b = a := by
      have := (List.mem_filter.mp (h ▸ List.mem_cons_self : b ∈ l.filter (fun x => decide (x = a)))).2
      simpa using this
    subst hb; simp [List.idxOf_cons]
theorem filter_ne_append_filter_eq_perm {α : Type} [DecidableEq α] (a : α) (l : List α) :
    (l.filter (fun x => !decide (x = a)) ++ l.filter (fun x => decide (x = a))).isPerm l = true := by
  rw [List.isPerm_iff]
  have := List.filter_append_perm (fun x => !decide (x = a)) l
  simpa using this
-- `c * b^m = b^x` and `b ∤ c`: `c = 1` (the exit of a loop dividing out `b`: verina_advanced_14, verina_advanced_23)
theorem eq_one_of_mul_pow_eq_pow (b c m x : Nat) (hb : 1 < b) (h : c * b ^ m = b ^ x) (hc : c % b ≠ 0) : c = 1 := by
  have hbm : 0 < b ^ m := Nat.pow_pos (by omega)
  rcases Nat.lt_or_ge x m with hx | hx
  · exfalso
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have h1 : b ^ x < b ^ m := Nat.pow_lt_pow_right hb hx
    have h2 : b ^ m ≤ c * b ^ m := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, x = m + k := ⟨x - m, by omega⟩
    rw [pow_add, mul_comm (b ^ m)] at h
    have hck : c = b ^ k := Nat.eq_of_mul_eq_mul_right hbm h
    cases k with
    | zero => simpa using hck
    | succ k => exfalso; apply hc; rw [hck, pow_succ]; simp
theorem pow_iff_of_factor (b n c : Nat) (hb : 1 < b) (h : ∃ m, n = c * b ^ m) (hc : c ≠ 1 → c % b ≠ 0) :
    c = 1 ↔ ∃ x, n = b ^ x := by
  obtain ⟨m, rfl⟩ := h
  constructor
  · rintro rfl; exact ⟨m, by simp⟩
  · rintro ⟨x, hx⟩
    by_contra hne
    exact hne (eq_one_of_mul_pow_eq_pow b c m x hb hx (hc hne))

-- the common divisors of `a` and `b` are the divisors of `g`: `g` is their greatest common divisor (he_013's Euclid exit)
theorem mod_left_of_common_divisors (a b g c : Nat) (hg : g > 0)
    (h : ∀ d, d > 0 → (a % d = 0 ∧ b % d = 0 ↔ g % d = 0 ∧ c % d = 0)) (hc : c = 0) : a % g = 0 :=
  ((h g hg).mpr ⟨Nat.mod_self g, by simp [hc]⟩).1
theorem mod_right_of_common_divisors (a b g c : Nat) (hg : g > 0)
    (h : ∀ d, d > 0 → (a % d = 0 ∧ b % d = 0 ↔ g % d = 0 ∧ c % d = 0)) (hc : c = 0) : b % g = 0 :=
  ((h g hg).mpr ⟨Nat.mod_self g, by simp [hc]⟩).2
theorem le_of_common_divisors (a b g c : Nat) (P : Nat → Prop) (hg : g > 0)
    (h : ∀ d, d > 0 → (a % d = 0 ∧ b % d = 0 ↔ g % d = 0 ∧ c % d = 0)) : ∀ d, P d → d > 0 → a % d = 0 → b % d = 0 → d ≤ g := by
  intro d _ hd ha hb
  exact Nat.le_of_dvd hg (Nat.dvd_of_mod_eq_zero ((h d hd).mp ⟨ha, hb⟩).1)
theorem arr_all_foldl_push_filter {α : Type} (p q : α → Bool) (a : Array α) :
    (Array.foldl (fun acc x => if p x = true then acc.push x else acc) #[] a).all q = (a.toList.filter p).all q := by
  rw [← Array.all_toList, arr_foldl_push_filter]

-- the `k` largest elements in ascending order (he_120: `(arr.mergeSort (· ≥ ·)).take k |>.reverse`)
theorem reverse_isPerm {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.reverse.isPerm l = true := by
  rw [List.isPerm_iff]; exact List.reverse_perm l
theorem sorted_reverse_of_ge (l : List Int) (h : l.Pairwise (· ≥ ·)) :
    ∀ i, i < l.reverse.length - 1 → l.reverse[i]! ≤ l.reverse[i + 1]! := by
  intro i hi
  have hp : l.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr h
  have hl : i + 1 < l.reverse.length := by omega
  rw [getElem!_pos _ i (by omega), getElem!_pos _ (i + 1) hl]
  exact List.pairwise_iff_getElem.mp hp i (i + 1) (by omega) hl (by omega)
theorem sorted_reverse_take_mergeSort_ge (arr : List Int) (k : Nat) :
    ∀ i, i < (List.take k (arr.mergeSort fun a b => decide (a ≥ b))).reverse.length - 1 →
      (List.take k (arr.mergeSort fun a b => decide (a ≥ b))).reverse[i]! ≤
        (List.take k (arr.mergeSort fun a b => decide (a ≥ b))).reverse[i + 1]! :=
  sorted_reverse_of_ge _ (List.Pairwise.take (pairwise_mergeSort_ge_int arr))

-- a palindrome by index (verina_basic_67: `x.reverse == x` against `∀ i < x.length, x[i]! = x[x.length - i - 1]!`)
theorem reverse_eq_self_iff_idx {α : Type} [Inhabited α] (l : List α) :
    l.reverse = l ↔ ∀ i, i < l.length → l[i]! = l[l.length - i - 1]! := by
  constructor
  · intro h i hi
    have hi' : l.length - i - 1 < l.length := by omega
    rw [getElem!_pos l i hi, getElem!_pos l _ hi']
    have e := congrArg (fun m => m[i]?) h
    simp only [List.getElem?_reverse hi, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : l.length - 1 - i < l.length)] at e
    have : l.length - 1 - i = l.length - i - 1 := by omega
    simp only [this, Option.some.injEq] at e
    exact e.symm
  · intro h
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi' : l.length - i - 1 < l.length := by omega
    have := h i h2
    rw [getElem!_pos l i h2, getElem!_pos l _ hi'] at this
    rw [List.getElem_reverse, this]
    congr 1; omega

-- the same with `==` (a Bool result: `result ↔ ...`) and in `simp`'s form of `l[j]!` (`l[j]?.getD default`)
theorem reverse_beq_self_iff_idx {α : Type} [Inhabited α] [BEq α] [LawfulBEq α] (l : List α) :
    (l.reverse == l) = true ↔ ∀ i, i < l.length → l[i]! = l[l.length - i - 1]! := by
  rw [beq_iff_eq]; exact reverse_eq_self_iff_idx l
theorem reverse_eq_self_iff_idx' {α : Type} [Inhabited α] (l : List α) :
    l.reverse = l ↔ ∀ i (h : i < l.length), l[i] = l[l.length - i - 1]?.getD default := by
  rw [reverse_eq_self_iff_idx]
  refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩ <;> have hj : l.length - i - 1 < l.length := by omega
  · have := h hi
    rw [getElem!_pos l i hi, getElem!_pos l _ hj] at this
    rw [List.getElem?_eq_getElem hj]; exact this
  · rw [getElem!_pos l i hi, getElem!_pos l _ hj, h hi, List.getElem?_eq_getElem hj]; rfl

-- sorted by a key, ties by value (he_116: `decide (ones a < ones b) || (ones a == ones b && a ≤ b)`); `grind +suggestions`
-- found this only while the library was small enough for its premise selection
theorem mergeSort_key_then_le (key : Int → Nat) (l : List Int) :
    ∀ i, i < (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && decide (a ≤ b)))).length - 1 →
      key (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && decide (a ≤ b))))[i]! <
          key (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && decide (a ≤ b))))[i + 1]! ∨
        (key (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && decide (a ≤ b))))[i]! =
            key (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && decide (a ≤ b))))[i + 1]! ∧
          (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && decide (a ≤ b))))[i]! ≤
            (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && decide (a ≤ b))))[i + 1]!) := by
  intro i hi
  have := mergeSort_sorted_by l (fun a b => decide (key a < key b) || (key a == key b && decide (a ≤ b)))
    (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) i hi
  simpa using this

-- two counters in one fold: `if p i then (if q i then first + 1 else second + 1)` counts the filters (he_107: even and odd
-- palindromes in one pass, against the specification's two `filter ... |>.length`)
theorem foldl_pair_count {α : Type} (l : List α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] (a b : Nat) :
    l.foldl (fun acc i => if p i then if q i then (acc.1 + 1, acc.2) else (acc.1, acc.2 + 1) else acc) (a, b) =
      (a + (l.filter fun i => decide (p i ∧ q i)).length, b + (l.filter fun i => decide (p i ∧ ¬ q i)).length) := by
  induction l generalizing a b with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq, ih] <;> omega
theorem foldl_pair_count_fst {α : Type} (l : List α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] (r : α → Bool)
    (hr : ∀ x, r x = true ↔ p x ∧ q x) :
    (l.foldl (fun acc i => if p i then if q i then (acc.1 + 1, acc.2) else (acc.1, acc.2 + 1) else acc) (0, 0)).1 =
      (l.filter r).length := by
  simp only [foldl_pair_count, Nat.zero_add]
  congr 1; apply List.filter_congr; intro x _
  exact Bool.eq_iff_iff.mpr (by simp [hr x])
theorem foldl_pair_count_snd {α : Type} (l : List α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] (r : α → Bool)
    (hr : ∀ x, r x = true ↔ p x ∧ ¬ q x) :
    (l.foldl (fun acc i => if p i then if q i then (acc.1 + 1, acc.2) else (acc.1, acc.2 + 1) else acc) (0, 0)).2 =
      (l.filter r).length := by
  simp only [foldl_pair_count, Nat.zero_add]
  congr 1; apply List.filter_congr; intro x _
  exact Bool.eq_iff_iff.mpr (by simp [hr x])

-- rounding half away from zero, for a non-negative rational: `⌊q + 1/2⌋` (he_099)
theorem floor_add_half_spec (q : ℚ) (h : q ≥ 0) :
    |q - (⌊q + 1 / 2⌋ : ℚ)| < 1 / 2 ∨ (|q - (⌊q + 1 / 2⌋ : ℚ)| = 1 / 2 ∧ |q| < |(⌊q + 1 / 2⌋ : ℚ)|) := by
  have h1 := Int.floor_le (q + 1 / 2)
  have h2 := Int.lt_floor_add_one (q + 1 / 2)
  rcases lt_or_eq_of_le h1 with h3 | h3
  · left; rw [abs_lt]; constructor <;> linarith
  · right
    have hr : (0 : ℚ) < (⌊q + 1 / 2⌋ : ℚ) := by linarith
    refine ⟨?_, ?_⟩
    · rw [h3]; norm_num [abs_of_neg]
    · rw [abs_of_nonneg h, abs_of_pos hr]; linarith

-- a list of characters as a string and back (he_027: `(l.map f).asString`)
theorem asString_toList' (l : List Char) : l.asString.toList = l := by simp [List.asString]
theorem asString_length' (l : List Char) : l.asString.length = l.length := by simp [List.asString]
theorem append_mk_toList (s : String) (l : List Char) : (s ++ String.mk l).toList = s.toList ++ l := by
  simp [String.toList_append, string_toList_mk]
theorem append_mk_length (s : String) (l : List Char) : (s ++ String.mk l).length = s.length + l.length := by
  simp [String.length_append, string_length_mk]
-- a string followed by a built one is one built string: `"0b" ++ String.mk l` is `String.mk (['0', 'b'] ++ l)`, the
-- form the binary-numeral lemmas are stated for (gpt-5.4-mini, he_103, 2026-11-11)
theorem append_mk_eq (s : String) (l : List Char) : s ++ String.mk l = String.mk (s.toList ++ l) := by
  rw [← String.toList_inj]; simp [String.toList_append, string_toList_mk]

-- binary numerals as `Nat.toDigits 2 v` (he_079, he_084, he_103 state them by these four properties)
theorem toDigits2_facts (v : Nat) :
    (Nat.toDigits 2 v).all (fun c => c == '0' || c == '1') = true ∧
    (Nat.toDigits 2 v).foldl (fun acc c => 2 * acc + (if c == '1' then 1 else 0)) 0 = v ∧
    (v = 0 → Nat.toDigits 2 v = ['0']) ∧ (v > 0 → (Nat.toDigits 2 v).head! = '1') := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases h0 : v = 0
    · subst h0
      simp [Nat.toDigits, Nat.toDigitsCore]
    · by_cases h1 : v / 2 = 0
      · have hv : v = 1 := by omega
        subst hv
        simp [Nat.toDigits, Nat.toDigitsCore]
      · have hlt : v / 2 < v := by omega
        have ihv := ih (v / 2) hlt
        have hsplit : Nat.toDigits 2 v = Nat.toDigits 2 (v / 2) ++ Nat.toDigits 2 (v % 2) := by
          rw [Nat.toDigits_append_toDigits (by norm_num) (by omega) (by omega)]
          congr 1; omega
        have hbit : Nat.toDigits 2 (v % 2) = [if v % 2 = 1 then '1' else '0'] := by
          rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h, Nat.toDigits, Nat.toDigitsCore]
        rw [hsplit, hbit]
        obtain ⟨ha, hf, _, hh⟩ := ihv
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.all_append, Bool.and_eq_true]
          refine ⟨ha, ?_⟩
          split <;> simp
        · rw [List.foldl_append, hf]
          simp only [List.foldl_cons, List.foldl_nil]
          split <;> simp_all <;> omega
        · intro hz; omega
        · intro _
          have hh' := hh (by omega)
          cases hA : Nat.toDigits 2 (v / 2) with
          | nil => rw [hA] at hh'; simp at hh'
          | cons a t => rw [hA] at hh'; simpa using hh'
theorem toDigits2_all01 (v : Nat) : (Nat.toDigits 2 v).all (fun c => c == '0' || c == '1') = true :=
  (toDigits2_facts v).1
theorem foldl_toDigits2 (v : Nat) :
    (Nat.toDigits 2 v).foldl (fun acc c => 2 * acc + (if c == '1' then 1 else 0)) 0 = v :=
  (toDigits2_facts v).2.1
theorem toDigits2_zero (v : Nat) (h : v = 0) : Nat.toDigits 2 v = ['0'] := (toDigits2_facts v).2.2.1 h
theorem toDigits2_head (v : Nat) (h : v > 0) : (Nat.toDigits 2 v).head! = '1' := (toDigits2_facts v).2.2.2 h
theorem toDigits_length_pos (b v : Nat) : 0 < (Nat.toDigits b v).length :=
  List.length_pos_iff.mpr Nat.toDigits_ne_nil
-- sorted by a key, ties in the order of the elements (he_149: strings by length, then alphabetically, the comparator
-- written `key a < key b || (key a == key b && !(b < a))`)
theorem mergeSort_key_then_not_lt {α : Type} [Inhabited α] [LinearOrder α] (key : α → Nat) (l : List α) :
    ∀ i, i < (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && !decide (b < a)))).length - 1 →
      key (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && !decide (b < a))))[i]! <
          key (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && !decide (b < a))))[i + 1]! ∨
        (key (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && !decide (b < a))))[i]! =
            key (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && !decide (b < a))))[i + 1]! ∧
          ¬ (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && !decide (b < a))))[i + 1]! <
            (l.mergeSort (fun a b => decide (key a < key b) || (key a == key b && !decide (b < a))))[i]!) := by
  intro i hi
  have := mergeSort_sorted_by l (fun a b => decide (key a < key b) || (key a == key b && !decide (b < a)))
    (fun a b c h1 h2 => by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt] at *
      rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
      · left; omega
      · left; omega
      · left; omega
      · right; exact ⟨by omega, le_trans h1' h2'⟩)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt]
      rcases Nat.lt_trichotomy (key a) (key b) with h | h | h
      · left; left; exact h
      · rcases le_total a b with h' | h'
        · left; right; exact ⟨h, h'⟩
        · right; right; exact ⟨h.symm, h'⟩
      · right; left; exact h) i hi
  simpa using this
-- the same two sorts with the comparator as one `decide` of a proposition, as the translation of L_spec's
-- `bool(k(a) < k(b) or k(a) == k(b) and a <= b)` gives it: the prover's verdict must not depend on which of the two
-- equivalent forms is written (gpt-5.4-mini, he_116 and he_149, 2026-11-10)
theorem mergeSort_key_then_le_prop (key : Int → Nat) (l : List Int) :
    ∀ i, i < (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b))).length - 1 →
      key (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i]! <
          key (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i + 1]! ∨
        (key (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i]! =
            key (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i + 1]! ∧
          (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i]! ≤
            (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i + 1]!) := by
  have h : (fun a b : Int => decide (key a < key b ∨ key a = key b ∧ a ≤ b)) =
      (fun a b => decide (key a < key b) || (key a == key b && decide (a ≤ b))) := by
    funext a b; rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
  rw [h]; exact mergeSort_key_then_le key l

theorem mergeSort_key_then_not_lt_prop {α : Type} [Inhabited α] [LinearOrder α] (key : α → Nat) (l : List α) :
    ∀ i, i < (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b))).length - 1 →
      key (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i]! <
          key (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i + 1]! ∨
        (key (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i]! =
            key (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i + 1]! ∧
          ¬ (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i + 1]! <
            (l.mergeSort (fun a b => decide (key a < key b ∨ key a = key b ∧ a ≤ b)))[i]!) := by
  have h : (fun a b : α => decide (key a < key b ∨ key a = key b ∧ a ≤ b)) =
      (fun a b => decide (key a < key b) || (key a == key b && !decide (b < a))) := by
    funext a b; rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
  rw [h]; exact mergeSort_key_then_not_lt key l
-- the index of a member (he_148: the planets between two named ones)
theorem getElem_bang_idxOf {α : Type} [Inhabited α] [BEq α] [LawfulBEq α] (l : List α) (x : α) (h : x ∈ l) :
    l[l.idxOf x]! = x := by
  rw [getElem!_pos l _ (List.idxOf_lt_length_of_mem h)]; exact List.getElem_idxOf _
theorem idxOf_lt_length' {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) (h : x ∈ l) : l.idxOf x < l.length :=
  List.idxOf_lt_length_of_mem h
theorem idxOf_lt_of_length_le {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) (n : Nat) (h : x ∈ l)
    (hn : l.length ≤ n) : l.idxOf x < n :=
  Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem h) hn
-- a property of every lowercase / uppercase letter or digit, checked on its finitely many codes by `decide` (he_050:
-- shifting a letter by 21 then by 5 gives it back)
theorem lower_cases (P : Char → Prop) (h : ∀ n, n < 26 → P (Char.ofNat (n + 97))) :
    ∀ c : Char, c.isLower = true → P c := by
  intro c hc
  have ha : ('a' : Char).val.toNat = 97 := by decide
  have hz : ('z' : Char).val.toNat = 122 := by decide
  have hl : 97 ≤ c.toNat ∧ c.toNat ≤ 122 := by
    unfold Char.isLower at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hc
    obtain ⟨h1, h2⟩ := hc
    rw [UInt32.le_iff_toNat_le] at h1 h2
    exact ⟨ha ▸ h1, hz ▸ h2⟩
  have := h (c.toNat - 97) (by omega)
  rwa [show c.toNat - 97 + 97 = c.toNat by omega, Char.ofNat_toNat] at this
theorem upper_cases (P : Char → Prop) (h : ∀ n, n < 26 → P (Char.ofNat (n + 65))) :
    ∀ c : Char, c.isUpper = true → P c := by
  intro c hc
  have ha : ('A' : Char).val.toNat = 65 := by decide
  have hz : ('Z' : Char).val.toNat = 90 := by decide
  have hl : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
    unfold Char.isUpper at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hc
    obtain ⟨h1, h2⟩ := hc
    rw [UInt32.le_iff_toNat_le] at h1 h2
    exact ⟨ha ▸ h1, hz ▸ h2⟩
  have := h (c.toNat - 65) (by omega)
  rwa [show c.toNat - 65 + 65 = c.toNat by omega, Char.ofNat_toNat] at this
theorem digit_cases (P : Char → Prop) (h : ∀ n, n < 10 → P (Char.ofNat (n + 48))) :
    ∀ c : Char, c.isDigit = true → P c := by
  intro c hc
  have ha : ('0' : Char).val.toNat = 48 := by decide
  have hz : ('9' : Char).val.toNat = 57 := by decide
  have hl : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    unfold Char.isDigit at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hc
    obtain ⟨h1, h2⟩ := hc
    rw [UInt32.le_iff_toNat_le] at h1 h2
    exact ⟨ha ▸ h1, hz ▸ h2⟩
  have := h (c.toNat - 48) (by omega)
  rwa [show c.toNat - 48 + 48 = c.toNat by omega, Char.ofNat_toNat] at this
-- a map that fixes every element satisfying `p`, on a list whose elements all satisfy `p`; and `all` after a map
theorem map_eq_self_of_all {α : Type} (l : List α) (f : α → α) (p : α → Bool) (hp : l.all p = true)
    (h : ∀ x, p x = true → f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp [h a hp.1, ih hp.2]
theorem all_map_of_all {α β : Type} (l : List α) (f : α → β) (p : α → Bool) (q : β → Bool) (hp : l.all p = true)
    (h : ∀ x, p x = true → q (f x) = true) : (l.map f).all q = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp [h a hp.1, ih hp.2]
-- a bounded search for a witness: ``(range (n + 1)).any p`` decides ``∃ m, p m`` once every witness is at most n
-- (Verina advanced_14: a power of 4, advanced_20: a decimal digit 8); used by the engine's bounded-search shape tactic
theorem any_range_iff (p : Nat → Bool) (n : Nat) (hb : ∀ m, p m = true → m ≤ n) :
    (List.range (n + 1)).any p = true ↔ ∃ m, p m = true := by
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨m, _, hm⟩; exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by have := hb m hm; omega, hm⟩
theorem lt_pow_self' (b m : Nat) (hb : 2 ≤ b) : m < b ^ m := Nat.lt_pow_self (by omega)
theorem le_pow_self' (b m : Nat) (hb : 2 ≤ b) : m ≤ b ^ m := (lt_pow_self' b m hb).le
-- a digit past the number's length is 0
theorem div_pow_eq_zero_of_lt (a b i : Nat) (hb : 2 ≤ b) (h : a < i) : a / b ^ i = 0 :=
  Nat.div_eq_of_lt (lt_trans h (lt_pow_self' b i hb))
-- ``∀ x ∈ s.toList.drop m`` by index into the array (Verina basic_46: nothing after the last position is the element)
theorem forall_mem_drop_toList_iff {α : Type} [Inhabited α] (s : Array α) (m : Nat) (P : α → Prop) :
    (∀ x ∈ s.toList.drop m, P x) ↔ ∀ k, m ≤ k → k < s.size → P s[k]! := by
  rw [forall_mem_drop_iff]
  constructor
  · intro h k hm hk; have := h k hm (by simpa using hk); rwa [toList_getElem_bang s k hk] at this
  · intro h k hm hk; have hk' : k < s.size := by simpa using hk
    rw [toList_getElem_bang s k hk']; exact h k hm hk'
-- a value among the sums of the pairs ``l[i] + l[j]`` (i < j) comes from such a pair (Verina advanced_78: the
-- precondition "exactly one pair sums to the target" means some pair does)
theorem pairsum_exists (l : List Int) (t : Int)
    (h : t ∈ (List.range l.length).flatMap (fun i => (l.drop (i + 1)).map (fun y => l[i]! + y))) :
    ∃ i j, i < j ∧ j < l.length ∧ l[i]! + l[j]! = t := by
  obtain ⟨i, hi, hy⟩ := List.mem_flatMap.mp h
  obtain ⟨y, hy1, hy2⟩ := List.mem_map.mp hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy1
  simp only [List.length_drop] at hk
  have hi' := List.mem_range.mp hi
  refine ⟨i, i + 1 + k, by omega, by omega, ?_⟩
  rw [List.getElem_drop] at hy2
  rw [getElem!_pos l (i + 1 + k) (by omega)]
  exact hy2
theorem pairsum_exists_of_count (l : List Int) (t : Int)
    (hc : ((List.range l.length).flatMap (fun i => (l.drop (i + 1)).map (fun y => l[i]! + y))).count t = 1) :
    ∃ i j, i < j ∧ j < l.length ∧ l[i]! + l[j]! = t :=
  pairsum_exists l t (List.count_pos_iff.mp (by omega))
-- between two consecutive squares, n is a square exactly when it is the lower one (Verina basic_48: the integer square
-- root loop's exit)
theorem sq_window (n r : Nat) (h : r * r ≤ n ∧ n < (r + 1) * (r + 1)) : (r * r = n ↔ ∃ i, i * i = n) := by
  constructor
  · rintro rfl; exact ⟨r, rfl⟩
  · rintro ⟨i, rfl⟩
    have h1 : r ≤ i := Nat.mul_self_le_mul_self_iff.mp h.1
    have h2 : i < r + 1 := Nat.mul_self_lt_mul_self_iff.mp h.2
    have : i = r := by omega
    rw [this]
theorem sq_window_decide (n r : Nat) (h : r * r ≤ n ∧ n < (r + 1) * (r + 1)) :
    (decide (r * r = n) = true ↔ ∃ i, i * i = n) := by
  simp only [decide_eq_true_eq]; exact sq_window n r h
-- a majority b leaves every other value at most half (Verina advanced_11)
theorem filter_le_half_or_eq {α : Type} [DecidableEq α] (l : List α) (a b : α)
    (hb : (l.filter (fun y => y = b)).length > l.length / 2) :
    (l.filter (fun y => y = a)).length ≤ l.length / 2 ∨ a = b := by
  by_cases h : a = b
  · exact Or.inr h
  · have := filter_pair_le l a b h; left; omega
-- n distinct values up to n miss exactly one of 0..n (Verina advanced_54: the missing number)
theorem range_not_subset (nums : List Nat) : ¬ (∀ x ∈ List.range (nums.length + 1), ¬ x ∉ nums) := by
  intro h
  have hsub : List.range (nums.length + 1) ⊆ nums := fun x hx => by have := h x hx; simpa using this
  have := (List.nodup_range.subperm hsub).length_le
  simp at this
theorem missing_unique (nums : List Nat) (hb : ∀ x ∈ nums, x ≤ nums.length) (hnd : nums.Nodup) (r : Nat)
    (hr : r ∈ List.range (nums.length + 1)) (hrn : r ∉ nums) (x : Nat) (hx : x ∈ List.range (nums.length + 1))
    (hxr : x ≠ r) : x ∈ nums := by
  by_contra hxn
  have hsub : nums ⊆ ((List.range (nums.length + 1)).erase x).erase r := by
    intro y hy
    have hyr : y ≠ r := fun e => hrn (e ▸ hy)
    have hyx : y ≠ x := fun e => hxn (e ▸ hy)
    rw [List.mem_erase_of_ne hyr, List.mem_erase_of_ne hyx]
    exact List.mem_range.mpr (by have := hb y hy; omega)
  have hl := (hnd.subperm hsub).length_le
  have hrmem : r ∈ (List.range (nums.length + 1)).erase x := (List.mem_erase_of_ne (Ne.symm hxr)).mpr hr
  rw [List.length_erase_of_mem hrmem, List.length_erase_of_mem hx] at hl
  simp at hl
  have := List.mem_range.mp hx
  have := List.mem_range.mp hr
  omega
-- the largest value of f over a non-empty list is attained (Verina advanced_55: the most frequent element)
theorem map_foldl_max_attained {α : Type} (xs : List α) (f : α → Nat) (hne : xs ≠ []) :
    ∃ y ∈ xs, f y = (xs.map f).foldl max 0 := by
  have hne' : xs.map f ≠ [] := by simpa using hne
  obtain ⟨h1, -⟩ := maxlist_nat _ hne'
  rw [List.contains_iff_mem, List.mem_map] at h1
  obtain ⟨y, hy, he⟩ := h1
  exact ⟨y, hy, he⟩
theorem not_all_ne_max {α : Type} (xs : List α) (f : α → Nat) (h : ∀ y ∈ xs, ¬ f y = (xs.map f).foldl max 0)
    (hne : xs ≠ []) : False := by
  obtain ⟨y, hy, he⟩ := map_foldl_max_attained xs f hne
  exact h y hy he
theorem not_all_ne_max_dec {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ y ∈ xs, ¬ decide (f y = (xs.map f).foldl max 0) = true) (hne : xs ≠ []) : False :=
  not_all_ne_max xs f (fun y hy he => h y hy (decide_eq_true he)) hne
-- an index taken modulo the length is in bounds when the list is not empty (Verina basic_39: rotate right)
theorem toNat_emod_lt (a : Int) (n : Nat) (h : n ≠ 0) : (a % (n : Int)).toNat < n := by
  have h1 := Int.emod_nonneg a (by omega : (n : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos a (by omega : (0 : Int) < n)
  omega
theorem getElem?_emod {α} (l : List α) (a : Int) (h : l.length ≠ 0) :
    l[(a % (l.length : Int)).toNat]? = some (l[(a % (l.length : Int)).toNat]'(toNat_emod_lt a _ h)) :=
  List.getElem?_eq_getElem _
theorem getD_emod {α} (l : List α) (a : Int) (d : α) (h : l.length ≠ 0) :
    l.getD (a % (l.length : Int)).toNat d = l[(a % (l.length : Int)).toNat]'(toNat_emod_lt a _ h) := by
  rw [List.getD_eq_getElem?_getD, getElem?_emod l a h]; rfl
-- ``a.any (· = x)`` is membership (Verina basic_22: ``inArray``)
theorem array_any_eq_iff_mem {α} [DecidableEq α] (a : Array α) (x : α) : (a.any fun y => decide (y = x)) = decide (x ∈ a) := by
  rw [Bool.eq_iff_iff, Array.any_eq_true]; simp [Array.mem_iff_getElem, eq_comm]
-- a property of every entry of a 2-D array, from the index form a row-by-row loop keeps (Verina basic_90)
theorem all_all_of_bang {α} [Inhabited α] (a : Array (Array α)) (P : α → Prop) [DecidablePred P] (i : Nat)
    (hi : a.size ≤ i) (h : ∀ k < i, ∀ j < (a[k]!).size, P (a[k]!)[j]!) : (a.all fun x => x.all fun e => decide (P e)) = true := by
  simp only [Array.all_eq_true, decide_eq_true_eq]
  intro k hk j hj
  have h1 := h k (by omega) j (by rw [getElem!_pos a k hk]; exact hj)
  simp only [getElem!_pos a k hk] at h1
  rwa [getElem!_pos _ j hj] at h1
-- a 2-D array whose rows all have the same size: each row has the size of row 0 (Verina basic_90)
theorem rect_row_size {α} [Inhabited α] (a : Array (Array α)) (h : List.Pairwise (fun x y => x.size = y.size) a.toList) :
    ∀ i < a.size, (a[i]!).size = (a[0]!).size := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; rfl
  · rw [List.pairwise_iff_getElem] at h
    have := h 0 i (by simp; omega) (by simpa using hi) h0
    simp only [Array.getElem_toList] at this
    rw [getElem!_pos a i hi, getElem!_pos a 0 (by omega)]; exact this.symm
-- quantifiers over ``zipIdx`` as indices, and the maximum of a list of pairs (Verina advanced_42)
theorem zipIdx_all_iff {α} [Inhabited α] (l : List α) (p : α × Nat → Bool) :
    l.zipIdx.all p = true ↔ ∀ i < l.length, p (l[i]!, i) = true := by
  simp only [List.all_eq_true, List.mem_iff_getElem, List.length_zipIdx]
  constructor
  · intro h i hi; have := h _ ⟨i, by simpa using hi, rfl⟩; simpa [List.getElem_zipIdx, getElem!_pos l i hi] using this
  · rintro h x ⟨i, hi, rfl⟩; have := h i (by simpa using hi); simpa [List.getElem_zipIdx, getElem!_pos l i (by simpa using hi)] using this
theorem zipIdx_any_iff {α} [Inhabited α] (l : List α) (p : α × Nat → Bool) :
    l.zipIdx.any p = true ↔ ∃ i < l.length, p (l[i]!, i) = true := by
  simp only [List.any_eq_true, List.mem_iff_getElem, List.length_zipIdx]
  constructor
  · rintro ⟨x, ⟨i, hi, rfl⟩, h⟩; exact ⟨i, by simpa using hi, by simpa [List.getElem_zipIdx, getElem!_pos l i (by simpa using hi)] using h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨_, ⟨i, by simpa using hi, rfl⟩, by simpa [List.getElem_zipIdx, getElem!_pos l i hi] using h⟩
theorem pairwise_zipIdx_iff {α} [Inhabited α] (l : List α) (R : α × Nat → α × Nat → Prop) :
    List.Pairwise R l.zipIdx ↔ ∀ i j, i < j → j < l.length → R (l[i]!, i) (l[j]!, j) := by
  rw [List.pairwise_iff_getElem]
  simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add]
  constructor
  · intro h i j hij hj; have := h i j (by omega) hj hij; rwa [getElem!_pos l i (by omega), getElem!_pos l j hj]
  · intro h i j hi hj hij; have := h i j hij hj; rwa [getElem!_pos l i hi, getElem!_pos l j hj] at this
theorem foldl_max_facts_eq (l : List Nat) (R : Nat) (h : l.foldl max 0 = R) : (R = 0 ∨ R ∈ l) ∧ ∀ x ∈ l, x ≤ R := by
  subst h; have := foldl_max_facts l 0; exact ⟨this.1, this.2.2⟩
theorem foldl_max_pairs (n m : Nat) (f : Nat → Nat → Nat) (R : Nat)
    (h : ((List.range n).flatMap fun i => (List.range m).map (f i)).foldl max 0 = R) :
    (R = 0 ∨ ∃ i < n, ∃ j < m, f i j = R) ∧ ∀ i < n, ∀ j < m, f i j ≤ R := by
  obtain ⟨h1, h2⟩ := foldl_max_facts_eq _ _ h
  refine ⟨?_, fun i hi j hj => h2 _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩)⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, hj, hx⟩ := List.mem_map.mp hx
    exact Or.inr ⟨i, List.mem_range.mp hi, j, List.mem_range.mp hj, hx⟩
-- a natural number is below a power of it with base at least 2, as integers (Verina advanced_23)
theorem int_lt_pow (b : Int) (x : Nat) (hb : 2 ≤ b) : (x : Int) < b ^ x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : Int) ≤ b)
  have : x < n ^ x := Nat.lt_pow_self (by omega)
  exact_mod_cast this
-- L_spec's `max(l)` / `min(l)` is Lean's `l.max?.get!`; the library is stated for `l.foldl max (l.headD 0)`, and the two
-- are equal for every list, `[]` included (gpt-5.4-mini, Verina advanced_2, 3, 29, 34, 2026-11-13)
theorem foldl_max_start {α : Type} [LinearOrder α] (s : List α) (a b : α) :
    s.foldl max (max a b) = max a (s.foldl max b) := by
  induction s generalizing b with
  | nil => rfl
  | cons y s ih => simp only [List.foldl_cons]; rw [max_assoc, ih]
theorem foldl_min_start {α : Type} [LinearOrder α] (s : List α) (a b : α) :
    s.foldl min (min a b) = min a (s.foldl min b) := by
  induction s generalizing b with
  | nil => rfl
  | cons y s ih => simp only [List.foldl_cons]; rw [min_assoc, ih]
theorem max_elim_eq_foldl {α : Type} [LinearOrder α] (t : List α) (x : α) :
    t.max?.elim x (max x) = t.foldl max x := by
  induction t generalizing x with
  | nil => rfl
  | cons y s ih => simp only [List.max?_cons, Option.elim_some, List.foldl_cons]; rw [ih, foldl_max_start]
theorem min_elim_eq_foldl {α : Type} [LinearOrder α] (t : List α) (x : α) :
    t.min?.elim x (min x) = t.foldl min x := by
  induction t generalizing x with
  | nil => rfl
  | cons y s ih => simp only [List.min?_cons, Option.elim_some, List.foldl_cons]; rw [ih, foldl_min_start]
theorem max_get_eq_foldl_nat (l : List Nat) : l.max?.get! = l.foldl max (l.headD 0) := by
  cases l with
  | nil => rfl
  | cons x t => simp [List.max?_cons, max_elim_eq_foldl]
theorem max_get_eq_foldl_int (l : List Int) : l.max?.get! = l.foldl max (l.headD 0) := by
  cases l with
  | nil => rfl
  | cons x t => simp [List.max?_cons, max_elim_eq_foldl]
theorem min_get_eq_foldl_nat (l : List Nat) : l.min?.get! = l.foldl min (l.headD 0) := by
  cases l with
  | nil => rfl
  | cons x t => simp [List.min?_cons, min_elim_eq_foldl]
theorem min_get_eq_foldl_int (l : List Int) : l.min?.get! = l.foldl min (l.headD 0) := by
  cases l with
  | nil => rfl
  | cons x t => simp [List.min?_cons, min_elim_eq_foldl]
-- for a list of naturals the maximum also folds from 0, the form a brute-force spec states (Verina advanced_29)
theorem max_get_eq_foldl_zero_nat (l : List Nat) : l.max?.get! = l.foldl max 0 := by
  rw [max_get_eq_foldl_nat]
  cases l with
  | nil => rfl
  | cons x t => simp [List.foldl_cons]
-- a search written as a fold is `any` / `all` (gpt-5.4-mini, Verina advanced_23: `foldl (acc || p x) false`)
theorem foldl_or_eq_any {α : Type} (p : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun acc x => acc || p x) b = (b || l.any p) := by
  induction l generalizing b with
  | nil => simp
  | cons x t ih => simp [List.foldl_cons, ih, Bool.or_assoc]
theorem foldl_and_eq_all {α : Type} (p : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun acc x => acc && p x) b = (b && l.all p) := by
  induction l generalizing b with
  | nil => simp
  | cons x t ih => simp [List.foldl_cons, ih, Bool.and_assoc]
theorem foldl_decide_or_eq_any {α : Type} (P : α → Prop) [DecidablePred P] (l : List α) (b : Bool) :
    l.foldl (fun acc x => decide (acc = true ∨ P x)) b = (b || l.any (fun x => decide (P x))) := by
  have e : (fun (acc : Bool) (x : α) => decide (acc = true ∨ P x)) = (fun acc x => acc || decide (P x)) := by
    funext acc x; cases acc <;> simp
  rw [e, foldl_or_eq_any]
-- the first element passing a filter is `find?` (gpt-5.4-mini, Verina advanced_35: `nums.filter(p)[0]`)
theorem filter_getElem_zero_eq_find {α : Type} [Inhabited α] (p : α → Bool) (l : List α) :
    (l.filter p)[0]! = (l.find? p).getD default := by
  induction l with
  | nil => rfl
  | cons x t ih => by_cases h : p x <;> simp [List.filter_cons, h, ih]
theorem filter_head_eq_find {α : Type} [Inhabited α] (p : α → Bool) (l : List α) :
    (l.filter p).head! = (l.find? p).getD default := by
  induction l with
  | nil => rfl
  | cons x t ih => by_cases h : p x <;> simp [List.filter_cons, h, ih]

-- counting: a filter by equality is a count; the element occurring once is unique and exists when the counts
-- list has exactly one 1 (Verina advanced_1: the single number)
theorem filter_eq_length_count {α : Type} [DecidableEq α] (l : List α) (x : α) :
    (l.filter (fun y => decide (y = x))).length = l.count x := by
  first | (rw [List.count_eq_length_filter]; congr 1; done) | (rw [List.count_eq_length_filter]; congr 1; apply List.filter_congr; intro y _; simp)

theorem count_one_unique {α : Type} [DecidableEq α] (l : List α)
    (h : (l.map (fun x => l.count x)).count 1 = 1) (a b : α)
    (hca : l.count a = 1) (hcb : l.count b = 1) : a = b := by
  by_contra hne
  have key : ∀ m : List α, (m.map (fun x => l.count x)).count 1 ≥ m.count a + m.count b := by
    intro m
    induction m with
    | nil => simp
    | cons y ys ih =>
      by_cases hya : y = a
      · subst hya; simp only [List.map_cons, List.count_cons, hca, beq_self_eq_true, if_true]
        have : (y == b) = false := by simp [hne]
        (try simp only [this, Bool.false_eq_true, ↓reduceIte, if_false]); omega
      · by_cases hyb : y = b
        · subst hyb; simp only [List.map_cons, List.count_cons, hcb, beq_self_eq_true, if_true]
          have : (y == a) = false := by simp [hya]
          (try simp only [this, Bool.false_eq_true, ↓reduceIte, if_false]); omega
        · simp only [List.map_cons, List.count_cons]
          have e1 : (y == a) = false := by simp [hya]
          have e2 : (y == b) = false := by simp [hyb]
          (try simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, if_false]); (try split) <;> omega
  have := key l
  omega

theorem count_one_exists {α : Type} [DecidableEq α] (l : List α)
    (h : (l.map (fun x => l.count x)).count 1 = 1) : ∃ x ∈ l, l.count x = 1 := by
  have h1 : 1 ∈ l.map (fun x => l.count x) := List.count_pos_iff.mp (by omega)
  simpa using h1
-- the element minimising a key, kept by a fold: it is in the list and its key is at most every key (Verina advanced_12)
theorem foldl_argmin_facts {α : Type} (key : α → Nat) (l : List α) : ∀ b : α,
    l.foldl (fun best y => if key y < key best then y else best) b ∈ b :: l ∧
    ∀ y ∈ b :: l, key (l.foldl (fun best y => if key y < key best then y else best) b) ≤ key y := by
  induction l with
  | nil => intro b; simp
  | cons a t ih =>
    intro b
    simp only [List.foldl_cons]
    split
    · obtain ⟨h1, h2⟩ := ih a
      refine ⟨by simp only [List.mem_cons] at h1 ⊢; tauto, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · have := h2 a (by simp); omega
      · exact h2 _ (by simp)
      · exact h2 y (by simp [hy])
    · obtain ⟨h1, h2⟩ := ih b
      refine ⟨by simp only [List.mem_cons] at h1 ⊢; tauto, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact h2 _ (by simp)
      · have := h2 b (by simp); omega
      · exact h2 y (by simp [hy])
-- sorted by a key, descending, then the first k: every element left out has a key at most every kept one
-- (Verina advanced_76: the k most frequent)
theorem pairwise_mergeSort_key_ge_nat {α : Type} (key : α → Nat) (l : List α) :
    List.Pairwise (fun a b => key b ≤ key a) (l.mergeSort (fun a b => decide (key b ≤ key a))) := by
  have := List.pairwise_mergeSort (le := fun a b : α => decide (key b ≤ key a)) (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
  simpa using this

theorem take_desc_cover {α : Type} (S : List α) (key : α → Nat) (hS : S.Pairwise (fun a b => key b ≤ key a)) (k : Nat)
    (x y : α) (hx : x ∈ S.take k) (hy : y ∈ S) : y ∈ S.take k ∨ key y ≤ key x := by
  by_cases h : y ∈ S.take k
  · exact Or.inl h
  · right
    have hy' : y ∈ S.drop k := by
      rw [← List.take_append_drop k S] at hy
      rcases List.mem_append.mp hy with h1 | h1
      · exact absurd h1 h
      · exact h1
    rw [← List.take_append_drop k S] at hS
    exact (List.pairwise_append.mp hS).2.2 x hx y hy'
-- `eraseDups` leaves no duplicates (advanced_76)
theorem nodup_eraseDups' {α : Type} [BEq α] [LawfulBEq α] : (l : List α) → l.eraseDups.Nodup
  | [] => by first | exact List.nodup_nil | (simp [List.eraseDups, List.eraseDupsBy]; done) | rfl
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups' _⟩
    rw [List.mem_eraseDups]; simp
termination_by l => l.length
decreasing_by
  all_goals (have := List.length_filter_le (fun b => !b == a) as; simp only [List.length_cons]; omega)


-- digit lists: `getLast!` of a non-empty list, the last digit of a positive number, all digits of a zero value
-- (Verina advanced_5: add two numbers)
theorem getLast_bang_eq {α : Type} [Inhabited α] (l : List α) (h : l ≠ []) : l.getLast! = l.getLast h := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp [List.getLast!]

theorem digits_getLast_bang_ne_zero (b n : Nat) (hb : 1 < b) (h : n ≠ 0) : (Nat.digits b n).getLast! ≠ 0 := by
  rw [getLast_bang_eq _ (Nat.digits_ne_nil_iff_ne_zero.mpr h)]
  exact Nat.getLast_digit_ne_zero b h

theorem ofDigits_eq_zero_all (b : Nat) (L : List Nat) (hb : 0 < b) (h : Nat.ofDigits b L = 0) : ∀ d ∈ L, d = 0 := by
  induction L with
  | nil => simp
  | cons d t ih =>
    rw [Nat.ofDigits_cons] at h
    have h1 : d = 0 := by omega
    have h2 : Nat.ofDigits b t = 0 := by
      rcases Nat.eq_zero_or_pos (Nat.ofDigits b t) with h3 | h3
      · exact h3
      · exfalso; have := Nat.mul_pos hb h3; omega
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact ih h2 x hx

theorem getLast_bang_mem {α : Type} [Inhabited α] (l : List α) (h : l ≠ []) : l.getLast! ∈ l := by
  rw [getLast_bang_eq _ h]; exact List.getLast_mem h

-- the maximum of a brute-force list of (start, length) pairs filtered by a property: 0 or attained, and an upper
-- bound of every length with the property (Verina advanced_30: the longest increasing streak)
theorem foldl_max_filter_flat (n m : Nat) (P : Nat → Nat → Bool) (R : Nat)
    (h : ((List.range n).flatMap fun s => (List.range m).filter (fun L => P s L)).foldl max 0 = R) :
    (R = 0 ∨ ∃ s < n, R < m ∧ P s R = true) ∧ ∀ s < n, ∀ L < m, P s L = true → L ≤ R := by
  obtain ⟨h1, h2⟩ := Refine.foldl_max_facts_eq _ _ h
  refine ⟨?_, fun s hs L hL hP => h2 _ (List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_filter.mpr ⟨List.mem_range.mpr hL, hP⟩⟩)⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp h1
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    exact Or.inr ⟨s, List.mem_range.mp hs, List.mem_range.mp hx1, hx2⟩

-- the maximum of ``(range n).map f`` (``foldl max 0``) for n > 0 is attained at some i and bounds every f j (Verina
-- advanced_38: the best interval to remove)
theorem argmax_spec : ∀ (n : Nat) (f : Nat → Nat), 0 < n → ∃ i, i < n ∧ f i = ((List.range n).map f).foldl max 0 ∧ ∀ j, j < n → f j ≤ ((List.range n).map f).foldl max 0 := by
  intro n f hn
  have hne : (List.range n).map f ≠ [] := List.ne_nil_of_mem (a := f 0) (List.mem_map.mpr ⟨0, List.mem_range.mpr hn, rfl⟩)
  obtain ⟨h1, h2⟩ := maxlist_nat _ hne
  rw [List.contains_iff_mem, List.mem_map] at h1
  obtain ⟨i, hi, hfi⟩ := h1
  refine ⟨i, List.mem_range.mp hi, hfi, ?_⟩
  intro j hj
  have := List.all_eq_true.mp h2 (f j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  simpa using this
-- the element minimising a key under any linear order, kept by a fold (Verina advanced_71: shortest, then lexicographically
-- smallest)
theorem fold_minkey : ∀ {α β : Type} [LinearOrder β] (f : α → β) (L : List α) (b : α), (L.foldl (fun best y => if f y < f best then y else best) b = b ∨ L.foldl (fun best y => if f y < f best then y else best) b ∈ L) ∧ f (L.foldl (fun best y => if f y < f best then y else best) b) ≤ f b ∧ ∀ y ∈ L, f (L.foldl (fun best y => if f y < f best then y else best) b) ≤ f y := by
  intro α β _ f L
  induction L with
  | nil => intro b; simp
  | cons a t ih =>
    intro b
    simp only [List.foldl_cons]
    by_cases hlt : f a < f b
    · rw [if_pos hlt]
      obtain ⟨h1, h2, h3⟩ := ih a
      refine ⟨?_, le_trans h2 (le_of_lt hlt), ?_⟩
      · rcases h1 with h | h
        · right; rw [h]; exact List.mem_cons_self
        · right; exact List.mem_cons_of_mem a h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h2
        · exact h3 x hx'
    · rw [if_neg hlt]
      obtain ⟨h1, h2, h3⟩ := ih b
      refine ⟨?_, h2, ?_⟩
      · rcases h1 with h | h
        · left; exact h
        · right; exact List.mem_cons_of_mem a h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans h2 (not_lt.mp hlt)
        · exact h3 x hx'

-- the shortest-then-smallest string of a list by ``toLex (length, s)``, "" for none (advanced_71)
theorem minlex_spec : ∀ (targets : List String), (let res := (match targets with | [] => "" | b :: t => (b :: t).foldl (fun best y => if toLex (y.length, y) < toLex (best.length, best) then y else best) b); (res = "" ∧ targets = []) ∨ (res ∈ targets ∧ ∀ r ∈ targets, r.length > res.length ∨ (r.length = res.length ∧ res ≤ r))) := by
  intro targets
  cases targets with
  | nil => dsimp only; left; exact ⟨rfl, rfl⟩
  | cons b t =>
    dsimp only
    right
    obtain ⟨h1, h2, h3⟩ := fold_minkey (fun s : String => toLex (s.length, s)) (b :: t) b
    generalize (b :: t).foldl (fun best y => if toLex (y.length, y) < toLex (best.length, best) then y else best) b = r at h1 h2 h3
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h
      · rw [h]; exact List.mem_cons_self
      · exact h
    · intro y hy
      have := h3 y hy
      rw [Prod.Lex.le_iff] at this
      simp only [ofLex_toLex] at this
      rcases this with h | ⟨h, h'⟩
      · left; exact h
      · right; exact ⟨h.symm, h'⟩


-- first occurrences: ``idxOf`` against indices and prefixes; deduplication keeping first occurrences, one step
-- (Verina basic_89: set to sequence)
theorem idxOf_le_of_getElem_int : ∀ (s : List Int) (k : Nat) (a : Int), s[k]? = some a → s.idxOf a ≤ k := by
  intro s k a h
  induction s generalizing k with
  | nil => simp at h
  | cons x t ih =>
    rcases k with _ | k
    · simp at h; subst h; simp
    · simp at h
      by_cases hxa : x = a
      · subst hxa; simp
      · have := ih k h
        simp [List.idxOf_cons, hxa]; omega
theorem idxOf_take_lt_int : ∀ (s : List Int) (i : Nat) (a : Int), a ∈ s.take i → s.idxOf a < i := by
  intro s i a h
  obtain ⟨k, hk, hka⟩ := List.getElem_of_mem h
  have hk' : k < i := by simp at hk; omega
  have hks : k < s.length := by simp at hk; omega
  have : s[k]? = some a := by
    rw [List.getElem?_eq_getElem hks]; simp at hka; simp [hka]
  have := idxOf_le_of_getElem_int s k a this
  omega
theorem idxOf_ge_of_not_mem_take_int : ∀ (s : List Int) (i : Nat) (x : Int), s[i]? = some x → x ∉ s.take i → i ≤ s.idxOf x := by
  intro s i x hx h
  have hmem : x ∈ s := List.mem_iff_getElem?.mpr ⟨i, hx⟩
  by_contra hlt
  have hlt' : s.idxOf x < i := by omega
  have h1 : s.idxOf x < s.length := List.idxOf_lt_length_of_mem hmem
  apply h
  have := List.getElem_idxOf h1
  rw [← this]
  exact List.mem_iff_getElem.mpr ⟨s.idxOf x, by simp; omega, by simp⟩
theorem dedup_step_int : ∀ (s : List Int) (i : Nat) (acc : List Int), (i ≤ s.length ∧ (∀ x, x ∈ acc ↔ x ∈ s.take i) ∧ acc.Nodup ∧ List.Pairwise (fun a b => s.idxOf a < s.idxOf b) acc) → i < s.length → (i + 1 ≤ s.length ∧ (∀ x, x ∈ (if acc.contains s[i]! then acc else acc ++ [s[i]!]) ↔ x ∈ s.take (i + 1)) ∧ ((if acc.contains s[i]! then acc else acc ++ [s[i]!])).Nodup ∧ List.Pairwise (fun a b => s.idxOf a < s.idxOf b) (if acc.contains s[i]! then acc else acc ++ [s[i]!])) := by
  intro s i acc hinv hg
  obtain ⟨_, hmem, hnd, hpw⟩ := hinv
  have htake : s.take (i + 1) = s.take i ++ [s[i]!] := take_succ_bang s i hg
  have hsi : s[i]? = some s[i]! := by rw [getElem!_pos s i hg]; exact List.getElem?_eq_getElem hg
  by_cases hc : acc.contains s[i]! = true
  · rw [if_pos hc]
    have hin : s[i]! ∈ acc := List.contains_iff_mem.mp hc
    have hin' := (hmem _).mp hin
    refine ⟨by omega, fun x => ?_, hnd, hpw⟩
    rw [hmem x, htake]
    constructor
    · intro h; exact List.mem_append.mpr (Or.inl h)
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact h
      · rw [List.mem_singleton] at h; rw [h]; exact hin'
  · rw [if_neg hc]
    have hnin : s[i]! ∉ acc := fun h => hc (List.contains_iff_mem.mpr h)
    refine ⟨by omega, fun x => ?_, ?_, ?_⟩
    · rw [List.mem_append, hmem x, htake, List.mem_append]
    · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb; subst hb
      intro hab; exact hnin (hab ▸ ha)
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb; subst hb
      have h1 := idxOf_take_lt_int s i a ((hmem a).mp ha)
      have hnt : s[i]! ∉ s.take i := fun h => hnin ((hmem _).mpr h)
      have h2 := idxOf_ge_of_not_mem_take_int s i _ hsi hnt
      omega

-- "first of the filter, if any, else d" written with an ``if`` on the filter's length is ``find?`` with a default
-- (gpt-oss-120b, Verina advanced_11)
theorem ite_filter_getElem_eq_find {α : Type} [Inhabited α] (l : List α) (p : α → Bool) (d : α) :
    (if (l.filter p).length > 0 then (l.filter p)[0]! else d) = (l.find? p).getD d := by
  induction l with
  | nil => simp
  | cons a t ih => by_cases h : p a = true <;> simp_all [List.filter_cons, List.find?_cons]
theorem ite_filter_ne_nil_eq_find {α : Type} [Inhabited α] (l : List α) (p : α → Bool) (d : α) :
    (if l.filter p ≠ [] then (l.filter p)[0]! else d) = (l.find? p).getD d := by
  rw [← ite_filter_getElem_eq_find]; congr 1; simp [List.length_pos_iff]

-- the maximum written as a fold with an ``if`` (``if x > acc then x else acc``) is ``foldl max`` (gpt-oss-120b, Verina
-- advanced_24, 2026-11-15)
theorem foldl_ite_gt_eq_max {α : Type} [LinearOrder α] (l : List α) (s : α) :
    l.foldl (fun acc x => if x > acc then x else acc) s = l.foldl max s := by
  congr 1; funext acc x; rw [ite_gt_eq_max, max_comm]
theorem foldl_ite_ge_eq_max {α : Type} [LinearOrder α] (l : List α) (s : α) :
    l.foldl (fun acc x => if x ≥ acc then x else acc) s = l.foldl max s := by
  congr 1; funext acc x; rw [ite_ge_eq_max, max_comm]

-- first and second occurrences (idxOf, then idxOf in the rest): the second occurrence of a repeated value is a
-- position where the value already occurred, and the first such position bounds it (gpt-oss-120b, Verina advanced_12)
theorem idxOf_le_of_getElem?' {α : Type} [BEq α] [LawfulBEq α] (s : List α) (k : Nat) (a : α) (h : s[k]? = some a) :
    s.idxOf a ≤ k := by
  induction s generalizing k with
  | nil => simp at h
  | cons x t ih =>
    rcases k with _ | k
    · simp at h; subst h; simp
    · simp at h
      by_cases hxa : x = a
      · subst hxa; simp
      · have := ih k h
        simp [List.idxOf_cons, hxa]; omega

theorem idxOf_lt_of_mem_take {α : Type} [BEq α] [LawfulBEq α] (s : List α) (i : Nat) (a : α) (h : a ∈ s.take i) :
    s.idxOf a < i := by
  obtain ⟨k, hk, hka⟩ := List.getElem_of_mem h
  have hk' : k < i := by simp at hk; omega
  have hks : k < s.length := by simp at hk; omega
  have : s[k]? = some a := by rw [List.getElem?_eq_getElem hks]; simp at hka; simp [hka]
  have := idxOf_le_of_getElem?' s k a this
  omega

theorem not_mem_take_idxOf {α : Type} [BEq α] [LawfulBEq α] (s : List α) (a : α) : a ∉ s.take (s.idxOf a) := by
  intro h; have := idxOf_lt_of_mem_take s _ a h; omega

-- the index of the second occurrence of l[j], when l[j] already occurs before j, is at most j
theorem secondOcc_le {α : Type} [BEq α] [LawfulBEq α] (l : List α) (j : Nat) (hj : j < l.length) (hm : l[j] ∈ l.take j) :
    l.idxOf l[j] + 1 + (l.drop (l.idxOf l[j] + 1)).idxOf l[j] ≤ j := by
  have h1 : l.idxOf l[j] < j := idxOf_lt_of_mem_take l j _ hm
  have h2 : (l.drop (l.idxOf l[j] + 1))[j - (l.idxOf l[j] + 1)]? = some l[j] := by
    rw [List.getElem?_drop]; rw [show l.idxOf l[j] + 1 + (j - (l.idxOf l[j] + 1)) = j by omega]
    exact List.getElem?_eq_getElem hj
  have := idxOf_le_of_getElem?' _ _ _ h2
  omega

-- a value occurring twice: its second occurrence is an index of the list holding it, after its first occurrence
theorem secondOcc_spec {α : Type} [BEq α] [LawfulBEq α] (l : List α) (v : α) (hc : l.count v ≥ 2) :
    l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v < l.length ∧
    l[l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v]? = some v ∧
    v ∈ l.take (l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v) := by
  have hv : v ∈ l := List.count_pos_iff.mp (by omega)
  have hk : l.idxOf v < l.length := List.idxOf_lt_length_of_mem hv
  have hlk : l[l.idxOf v] = v := List.getElem_idxOf hk
  have hsplit := List.take_append_drop (l.idxOf v + 1) l
  have htake : (l.take (l.idxOf v + 1)).count v = 1 := by
    rw [List.take_succ, List.count_append]
    have : v ∉ l.take (l.idxOf v) := not_mem_take_idxOf l v
    rw [List.count_eq_zero.mpr this, List.getElem?_eq_getElem hk]; simp [hlk]
  have hdrop : (l.drop (l.idxOf v + 1)).count v ≥ 1 := by
    have := congrArg (List.count v) hsplit; rw [List.count_append] at this; omega
  have hmem : v ∈ l.drop (l.idxOf v + 1) := List.count_pos_iff.mp (by omega)
  have hm : (l.drop (l.idxOf v + 1)).idxOf v < (l.drop (l.idxOf v + 1)).length := List.idxOf_lt_length_of_mem hmem
  have hget : (l.drop (l.idxOf v + 1))[(l.drop (l.idxOf v + 1)).idxOf v] = v := List.getElem_idxOf hm
  simp only [List.length_drop] at hm
  refine ⟨by omega, ?_, ?_⟩
  · have e : l[l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v]? = (l.drop (l.idxOf v + 1))[(l.drop (l.idxOf v + 1)).idxOf v]? := by
      rw [List.getElem?_drop]
    rw [e, List.getElem?_eq_getElem (by simp; omega), hget]
  · rw [List.mem_take_iff_getElem]; exact ⟨l.idxOf v, by simp; omega, hlk⟩

-- no element occurs in the part before it: no duplicates (gpt-oss-120b, Verina advanced_12, the "none" case)
theorem nodup_of_not_mem_take {α : Type} [BEq α] [LawfulBEq α] [Inhabited α] (l : List α)
    (h : ¬ ∃ i, i < l.length ∧ l[i]! ∈ l.take i) : l.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro a b ha hb hab heq
  apply h; refine ⟨b, hb, ?_⟩
  rw [getElem!_pos l b hb, ← heq]
  exact List.mem_take_iff_getElem.mpr ⟨a, by simp; omega, rfl⟩

-- the longest list when the lengths are cast to Int inside the map (gpt-oss-120b, Verina advanced_24)
theorem foldl_max_cast_int (l : List Nat) (s : Nat) :
    (l.map (fun (x : Nat) => ((x : Nat) : Int))).foldl max ((s : Nat) : Int) = ((l.foldl max s : Nat) : Int) := by
  induction l generalizing s with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.foldl_cons]; rw [← Nat.cast_max, ih]

theorem maxlen_spec_int {α : Type} (L : List (List α)) (hn : [] ∈ L) :
    L.any (fun a => decide ((a.length : Int) = (L.map (fun (l : List α) => ((l.length : Nat) : Int))).foldl max 0)) = true ∧
    L.all (fun a => decide ((a.length : Int) ≤ (L.map (fun (l : List α) => ((l.length : Nat) : Int))).foldl max 0)) = true := by
  have e : (L.map (fun (l : List α) => ((l.length : Nat) : Int))) = ((L.map List.length).map (fun (x : Nat) => ((x : Nat) : Int))) := by
    simp [List.map_map]
  rw [e, show (0 : Int) = ((0 : Nat) : Int) from rfl, foldl_max_cast_int]
  simp only [Nat.cast_inj, Nat.cast_le]
  exact maxlen_spec L hn
-- a power of two times an odd number is a power of two only when the odd number is 1, over Int (the exit of a loop
-- halving an even number: gpt-oss-120b, Verina advanced_23)
theorem pow2_mul_odd_int (k : Nat) : ∀ (x : Nat) (m : Int), m % 2 ≠ 0 → (2 : Int) ^ x = 2 ^ k * m → m = 1 := by
  induction k with
  | zero =>
    intro x m hm h
    cases x with
    | zero => simp at h; omega
    | succ x => rw [pow_succ] at h; simp at h; omega
  | succ k ih =>
    intro x m hm h
    cases x with
    | zero =>
      have e : (2 : Int) ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
      rw [e] at h; simp at h; omega
    | succ x =>
      rw [pow_succ, pow_succ] at h
      exact ih x m hm (by linarith [h])
-- the lists whose elements each occur at most k times, by length, are those whose list of counts is at most k
-- (a specification that maps each list to its counts first: gpt-oss-120b, Verina advanced_29)
theorem filter_all_count_map_length {α : Type} [BEq α] (L : List (List α)) (k : Nat) :
    (L.filter (fun arr => arr.all (fun x => decide (arr.count x ≤ k)))).map List.length =
    ((L.map (fun arr => arr.map (fun x => arr.count x))).filter (fun arr => arr.all (fun x => decide (x ≤ k)))).map List.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons, List.all_map, Function.comp_def]
    split <;> simp_all
-- the largest `f x` folded over the list itself, `foldl (fun acc l => if len l > acc then len l else acc)`, is the maximum
-- of the mapped list (gpt-oss-120b, Verina advanced_24, 2026-11-16)
theorem foldl_ite_gt_map {α β : Type} [LinearOrder β] (f : α → β) (L : List α) : ∀ (s : β),
    L.foldl (fun acc x => if f x > acc then f x else acc) s = (L.map f).foldl max s := by
  induction L with
  | nil => intro s; rfl
  | cons a t ih => intro s; simp only [List.foldl_cons, List.map_cons]; rw [ih, ite_gt_eq_max, max_comm]
-- "0 when the list is empty, else its maximum" (the maximum folded from the first element) is 0 for an empty list, and a
-- member that bounds every member otherwise (gpt-oss-120b, Verina advanced_44, 2026-11-16)
theorem max_or_zero_spec (L : List Int) :
    (L.length = 0 → (if L.length = 0 then (0 : Int) else L.foldl max L[0]!) = 0) ∧
    (L.length > 0 → (if L.length = 0 then (0 : Int) else L.foldl max L[0]!) ∈ L ∧
      L.all (fun s => decide (s ≤ (if L.length = 0 then (0 : Int) else L.foldl max L[0]!))) = true) := by
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  rw [if_neg (by omega)]
  cases L with
  | nil => simp at h
  | cons a t =>
    have e : (a :: t)[0]! = a := by simp
    rw [e]
    obtain ⟨h1, -, h3⟩ := foldl_max_facts (a :: t) a
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · rw [h1]; simp
      · exact h1
    · simp only [List.all_eq_true, decide_eq_true_eq]; exact h3
-- all subsequences built by a fold `acc ++ acc.map (x :: ·)` from `[[]]` keep the empty one; and a list holding 0 contains
-- its `foldl max 0`, which bounds every member (gpt-oss-120b, Verina advanced_4, 2026-11-16: longest increasing
-- subsequence, "result is a length of one and bounds all")
-- the maximum folded from a seed in the list is in the list and bounds it (gpt-oss-120b, Verina advanced_44, 2026-11-16:
-- `S.foldl(max, S[0])` / `max(S)` in the case "S is not empty")
theorem foldl_max_seed_spec {α : Type} [LinearOrder α] (L : List α) (s : α) (hs : s ∈ L) :
    L.foldl max s ∈ L ∧ L.all (fun x => decide (x ≤ L.foldl max s)) = true := by
  obtain ⟨h1, -, h3⟩ := foldl_max_facts L s
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · rw [h1]; exact hs
    · exact h1
  · simp only [List.all_eq_true, decide_eq_true_eq]; exact h3
theorem nil_mem_foldl_append_map {α : Type} (l : List α) : ∀ (acc : List (List α)), [] ∈ acc →
    [] ∈ l.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) acc := by
  induction l with
  | nil => intro acc h; exact h
  | cons x t ih => intro acc h; exact ih _ (List.mem_append_left _ h)
theorem foldl_max_zero_contains_all_int (L : List Int) (h0 : (0 : Int) ∈ L) :
    L.contains (L.foldl max 0) = true ∧ L.all (fun x => decide (x ≤ L.foldl max 0)) = true := by
  obtain ⟨h1, -, h3⟩ := foldl_max_facts L 0
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · rw [h1]; simpa using h0
    · simpa using h1
  · simp only [List.all_eq_true, decide_eq_true_eq]; exact h3
theorem foldl_max_zero_contains_all_nat (L : List Nat) (h0 : (0 : Nat) ∈ L) :
    L.contains (L.foldl max 0) = true ∧ L.all (fun x => decide (x ≤ L.foldl max 0)) = true := by
  obtain ⟨h1, -, h3⟩ := foldl_max_facts L 0
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · rw [h1]; simpa using h0
    · simpa using h1
  · simp only [List.all_eq_true, decide_eq_true_eq]; exact h3
-- pigeonhole: 0..i all in l makes l longer than i (the variant `len(l) - i` of the loop "count up while i is in l";
-- gpt-oss-120b, Verina advanced_73 smallest missing number, 2026-11-17)
theorem lt_length_of_forall_lt_mem (l : List Nat) (i : Nat) (h : ∀ k, k < i → k ∈ l) (hi : i ∈ l) :
    i < l.length := by
  have hsub : Finset.range (i + 1) ⊆ l.toFinset := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [List.mem_toFinset]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
    · exact h k h'
    · exact h' ▸ hi
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  have h2 := List.toFinset_card_le l
  omega

-- n distinct numbers, each at most n, leave out exactly one of 0..n (the "missing number"; Verina advanced_54)
theorem nodup_bounded_missing (l : List Nat) (h1 : ∀ x ∈ l, x ≤ l.length) (h2 : l.Nodup) :
    ∃ m, m ≤ l.length ∧ m ∉ l ∧ ∀ x, x ≤ l.length → x ≠ m → x ∈ l := by
  classical
  have hsub : l.toFinset ⊆ Finset.range (l.length + 1) := by
    intro x hx
    simp only [List.mem_toFinset] at hx
    simp only [Finset.mem_range]
    have := h1 x hx
    omega
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup h2
  have hdiff : (Finset.range (l.length + 1) \ l.toFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_range]
    omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hdiff
  have hmem : m ∈ Finset.range (l.length + 1) \ l.toFinset := by rw [hm]; simp
  simp only [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset] at hmem
  refine ⟨m, by omega, hmem.2, fun x hx hne => ?_⟩
  by_contra hxl
  have hx' : x ∈ Finset.range (l.length + 1) \ l.toFinset := by
    simp only [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset]
    exact ⟨by omega, hxl⟩
  rw [hm, Finset.mem_singleton] at hx'
  exact hne hx'

-- the first element of a filter, when some element passes it: a member that passes
theorem headD_filter_spec {α : Type} (l : List α) (p : α → Bool) (d : α) (h : ∃ x ∈ l, p x) :
    (l.filter p).headD d ∈ l ∧ p ((l.filter p).headD d) := by
  obtain ⟨x, hx, hp⟩ := h
  have hne : l.filter p ≠ [] := by
    intro h0
    have := List.mem_filter.mpr ⟨hx, hp⟩
    rw [h0] at this
    simp at this
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
  have ha : a ∈ l.filter p := by rw [ht]; simp
  rw [ht, List.headD_cons]
  exact List.mem_filter.mp ha

-- the pairs i < j < n with p i j in the brute-force order (i, then j): its first is the lexicographically least
-- ("the first pair summing to target"; gpt-oss-120b, Verina advanced_79, 2026-11-19)
theorem pairs_mem (n : Nat) (p : Nat → Nat → Bool) (x : Nat × Nat) :
    x ∈ (List.range n).flatMap (fun i => ((List.range' (i + 1) (n - (i + 1))).filter (p i)).map (fun j => (i, j))) ↔
    x.1 < x.2 ∧ x.2 < n ∧ p x.1 x.2 = true := by
  obtain ⟨a, b⟩ := x
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hp⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨by omega, by omega, hp⟩
  · rintro ⟨h1, h2, hp⟩
    exact ⟨a, by omega, b, ⟨by omega, hp⟩, rfl⟩

theorem pairs_sorted (n : Nat) (p : Nat → Nat → Bool) :
    ((List.range n).flatMap (fun i => ((List.range' (i + 1) (n - (i + 1))).filter (p i)).map (fun j => (i, j)))).Pairwise
      (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    apply List.Pairwise.filter
    exact (List.pairwise_lt_range' (s := i + 1) (n := n - (i + 1))).imp (fun h => Or.inr ⟨rfl, h⟩)
  · apply List.pairwise_lt_range.imp
    intro a b hab x hx y hy
    simp only [List.mem_map, List.mem_filter] at hx hy
    obtain ⟨j, _, rfl⟩ := hx
    obtain ⟨k, _, rfl⟩ := hy
    exact Or.inl hab

theorem pairs_head?_none {n : Nat} {p : Nat → Nat → Bool}
    (h : ((List.range n).flatMap (fun i => ((List.range' (i + 1) (n - (i + 1))).filter (p i)).map (fun j => (i, j)))).head? = none) :
    ∀ i j, i < j → j < n → p i j = false := by
  intro i j hij hj
  by_contra hp
  have hm := (pairs_mem n p (i, j)).mpr ⟨hij, hj, by simpa using hp⟩
  rw [List.head?_eq_none_iff] at h
  rw [h] at hm
  simp at hm

theorem pairs_head?_some {n : Nat} {p : Nat → Nat → Bool} {a b : Nat}
    (h : ((List.range n).flatMap (fun i => ((List.range' (i + 1) (n - (i + 1))).filter (p i)).map (fun j => (i, j)))).head? = some (a, b)) :
    a < b ∧ b < n ∧ p a b = true ∧ (∀ i j, i < a → i < j → j < n → p i j = false) ∧
      ∀ j, a < j → j < b → p a j = false := by
  have hsort := pairs_sorted n p
  obtain ⟨rest, hP⟩ : ∃ rest, (List.range n).flatMap (fun i => ((List.range' (i + 1) (n - (i + 1))).filter (p i)).map (fun j => (i, j))) = (a, b) :: rest := by
    revert h
    cases (List.range n).flatMap (fun i => ((List.range' (i + 1) (n - (i + 1))).filter (p i)).map (fun j => (i, j))) with
    | nil => intro h; simp at h
    | cons x rest => intro h; simp at h; exact ⟨rest, by rw [h]⟩
  have hmem := pairs_mem n p
  rw [hP] at hmem hsort
  obtain ⟨h1, h2, h3⟩ := (hmem (a, b)).mp (by simp)
  rw [List.pairwise_cons] at hsort
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro i j hi hij hj
    by_contra hp
    have hm := (hmem (i, j)).mpr ⟨hij, hj, by simpa using hp⟩
    rcases List.mem_cons.mp hm with he | he
    · simp only [Prod.mk.injEq] at he; omega
    · have := hsort.1 _ he; simp only at this; omega
  · intro j hj1 hj2
    by_contra hp
    have hm := (hmem (a, j)).mpr ⟨hj1, by omega, by simpa using hp⟩
    rcases List.mem_cons.mp hm with he | he
    · simp only [Prod.mk.injEq] at he; omega
    · have := hsort.1 _ he; simp only at this; omega

-- a strictly increasing list of naturals has ``k ≤ l[k]``; the first index where ``l[i] ≠ i`` is a value missing from the
-- list (Verina advanced_73: the smallest missing number of a sorted list)
theorem nat_lt_sorted_idx_le (l : List Nat) (h : List.Pairwise (· < ·) l) :
    ∀ k, k < l.length → k ≤ l[k]! := by
  intro k
  induction k with
  | zero => intro _; omega
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := List.pairwise_iff_getElem.mp h k (k + 1) (by omega) hk (by omega)
    rw [getElem!_pos l k (by omega)] at h1
    rw [getElem!_pos l (k + 1) hk]
    omega

theorem sorted_nat_not_mem (l : List Nat) (h : List.Pairwise (· < ·) l) (i : Nat)
    (h1 : ∀ k, k < i → l[k]! = k) (hg : ¬ (i < l.length ∧ l[i]! = i)) : i ∉ l := by
  intro hm
  obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hm
  rcases Nat.lt_trichotomy j i with hlt | heq | hgt
  · have := h1 j hlt; rw [getElem!_pos l j hj] at this; omega
  · subst heq; exact hg ⟨hj, by rw [getElem!_pos l j hj]; exact hji⟩
  · have hi : i < l.length := by omega
    have h4 := List.pairwise_iff_getElem.mp h i j hi hj hgt
    have h5 := nat_lt_sorted_idx_le l h i hi
    rw [getElem!_pos l i hi] at h5
    omega

theorem idx_prefix_mem (l : List Nat) (i : Nat) (h1 : ∀ k, k < i → l[k]! = k) (hi : i ≤ l.length) :
    ∀ c, c < i → c ∈ l := by
  intro c hc
  have h := h1 c hc
  rw [getElem!_pos l c (by omega)] at h
  rw [← h]
  exact List.getElem_mem _

-- a list sorted by ``≤``: a value above every element before index i, with i at the end or ``l[i]`` above it, is missing
-- (Verina basic_33: the smallest missing number of a sorted list, the scan stopping at ``s[i] > m``)
theorem sorted_le_not_mem (l : List Nat) (h : List.Pairwise (· ≤ ·) l) (i m : Nat) (hi : i ≤ l.length)
    (hlt : ∀ j, j < i → l[j]! < m) (hg : ¬ (i < l.length ∧ l[i]! ≤ m)) : m ∉ l := by
  intro hm
  obtain ⟨k, hk, hkm⟩ := List.getElem_of_mem hm
  by_cases hki : k < i
  · have := hlt k hki; rw [getElem!_pos l k hk] at this; omega
  · have hi' : i < l.length := by omega
    have h4 : l[i] ≤ l[k] := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hki) with he | hlt'
      · subst he; exact Nat.le_refl _
      · exact List.pairwise_iff_getElem.mp h i k hi' hk hlt'
    apply hg; refine ⟨hi', ?_⟩; rw [getElem!_pos l i hi']; omega

-- a maximum folded from the list's first element, ``l[0]!`` or ``l.head!``, is the ``headD 0`` form ``maxlist_int`` states
-- (Verina advanced_45: the largest subarray sum)
theorem getElem_zero_bang_eq_headD_int (L : List Int) : L[0]! = L.headD 0 := by
  cases L <;> rfl
theorem head_bang_eq_headD_int (L : List Int) : L.head! = L.headD 0 := by
  cases L <;> rfl
-- running minimum / maximum over a prefix and pairs indexed by ``zipIdx`` (issue #2: the one-pass loops models write,
-- whose invariant restates the specification on ``l.take i``; gpt-5.4, Verina advanced_42, 2026-12-10). A value named
-- as the minimum of a non-empty list is the member below every member (``eq_min_get_iff``), so the step from
-- ``take i`` to ``take (i + 1)`` is membership facts the automation can use
theorem min_get_append_one {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (x : α) (h : l ≠ []) :
    (l ++ [x]).min?.get! = min l.min?.get! x := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [List.min?_cons, min_elim_eq_foldl, List.foldl_append]
theorem min_get_le_of_mem {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (x : α) (h : x ∈ l) :
    l.min?.get! ≤ x := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h)
  simp only [List.min?_cons, Option.get!_some, min_elim_eq_foldl]
  rcases List.mem_cons.mp h with rfl | h
  · exact foldl_min_le_start _ _
  · exact foldl_min_le _ _ _ h
theorem le_max_get_of_mem {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (x : α) (h : x ∈ l) :
    x ≤ l.max?.get! := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h)
  simp only [List.max?_cons, Option.get!_some, max_elim_eq_foldl]
  rcases List.mem_cons.mp h with rfl | h
  · exact start_le_foldl_max _ _
  · exact le_foldl_max _ _ _ h
theorem min_get_mem {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (h : l ≠ []) : l.min?.get! ∈ l := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [List.min?_cons, Option.get!_some, min_elim_eq_foldl]
  exact List.mem_cons.mpr ((foldl_min_facts t a).1.imp id id)
theorem max_get_mem {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (h : l ≠ []) : l.max?.get! ∈ l := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [List.max?_cons, Option.get!_some, max_elim_eq_foldl]
  exact List.mem_cons.mpr ((foldl_max_facts t a).1.imp id id)
-- a value named as the minimum (maximum) of a non-empty list is the member below (above) every member
theorem eq_min_get_iff {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (m : α) (h : l ≠ []) :
    m = l.min?.get! ↔ m ∈ l ∧ ∀ x ∈ l, m ≤ x := by
  constructor
  · rintro rfl; exact ⟨min_get_mem l h, fun x hx => min_get_le_of_mem l x hx⟩
  · rintro ⟨hm, hle⟩; exact le_antisymm (hle _ (min_get_mem l h)) (min_get_le_of_mem l m hm)
theorem eq_max_get_iff {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (m : α) (h : l ≠ []) :
    m = l.max?.get! ↔ m ∈ l ∧ ∀ x ∈ l, x ≤ m := by
  constructor
  · rintro rfl; exact ⟨max_get_mem l h, fun x hx => le_max_get_of_mem l x hx⟩
  · rintro ⟨hm, hle⟩; exact le_antisymm (le_max_get_of_mem l m hm) (hle _ (max_get_mem l h))
-- Python's `max(l) if l else None` as Lean's `l.max?`: none for the empty list, else some member above every member
-- (gpt-4.1, HumanEval 136, 2026-12-28: `(negs.max?, poss.min?)`; split on these, the rest is filter membership)
theorem opt_max_cases {α : Type} [LinearOrder α] [Inhabited α] (l : List α) :
    (l.max? = none ∧ l = []) ∨ ∃ a, l.max? = some a ∧ a ∈ l ∧ ∀ x ∈ l, x ≤ a := by
  cases l with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons y t =>
    have hs : (y :: t).max? = some (y :: t).max?.get! := by simp [List.max?_cons]
    exact Or.inr ⟨_, hs, max_get_mem _ (List.cons_ne_nil _ _), fun x hx => le_max_get_of_mem _ x hx⟩
theorem opt_min_cases {α : Type} [LinearOrder α] [Inhabited α] (l : List α) :
    (l.min? = none ∧ l = []) ∨ ∃ a, l.min? = some a ∧ a ∈ l ∧ ∀ x ∈ l, a ≤ x := by
  cases l with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons y t =>
    have hs : (y :: t).min? = some (y :: t).min?.get! := by simp [List.min?_cons]
    exact Or.inr ⟨_, hs, min_get_mem _ (List.cons_ne_nil _ _), fun x hx => min_get_le_of_mem _ x hx⟩
/-- A search from the right (Python's `next((i for i in range(b - 1, a - 1, -1) if p(i)), None)`): nothing in `[a, a+n)`
satisfies `p`, or the found index is the largest that does. -/
theorem find_reverse_range'_cases (p : ℕ → Bool) (a n : ℕ) :
    ((List.range' a n).reverse.find? p = none ∧ ∀ i, a ≤ i → i < a + n → p i = false) ∨
    ∃ b, (List.range' a n).reverse.find? p = some b ∧ a ≤ b ∧ b < a + n ∧ p b = true ∧
      ∀ j, b < j → j < a + n → p j = false := by
  induction n with
  | zero => left; exact ⟨by simp, fun i h1 h2 => by omega⟩
  | succ n ih =>
    rw [List.range'_concat, Nat.one_mul, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.find?_cons]
    cases hp : p (a + n) with
    | true => exact Or.inr ⟨a + n, rfl, by omega, by omega, hp, fun j h1 h2 => by omega⟩
    | false =>
      rcases ih with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
      · refine Or.inl ⟨h1, fun i hi1 hi2 => ?_⟩
        by_cases hi : i < a + n
        · exact h2 i hi1 hi
        · have : i = a + n := by omega
          subst this; exact hp
      · refine Or.inr ⟨b, h1, h2, by omega, h4, fun j hj1 hj2 => ?_⟩
        by_cases hj : j < a + n
        · exact h5 j hj1 hj
        · have : j = a + n := by omega
          subst this; exact hp
theorem find_reverse_range_cases (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).reverse.find? p = none ∧ ∀ i, i < n → p i = false) ∨
    ∃ b, (List.range n).reverse.find? p = some b ∧ b < n ∧ p b = true ∧ ∀ j, b < j → j < n → p j = false := by
  rw [List.range_eq_range']
  rcases find_reverse_range'_cases p 0 n with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1, fun i hi => h2 i (Nat.zero_le _) (by omega)⟩
  · exact Or.inr ⟨b, h1, by omega, h4, fun j hj1 hj2 => h5 j hj1 (by omega)⟩
theorem mem_zipIdx_facts {α : Type} (l : List α) (x : α × Nat) (h : x ∈ l.zipIdx) : x.1 ∈ l ∧ x.2 < l.length := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  exact ⟨List.mem_of_getElem? h, (List.getElem?_eq_some_iff.mp h).1⟩
theorem min_get_pair {α : Type} [LinearOrder α] [Inhabited α] (a b : α) : [a, b].min?.get! = min a b := by
  simp [List.min?_cons, min_elim_eq_foldl]
theorem max_get_pair {α : Type} [LinearOrder α] [Inhabited α] (a b : α) : [a, b].max?.get! = max a b := by
  simp [List.max?_cons, max_elim_eq_foldl]
theorem exists_zipIdx_of_mem {α : Type} (l : List α) (x : α) (h : x ∈ l) : ∃ k, (x, k) ∈ l.zipIdx ∧ k < l.length := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨k, List.mem_zipIdx_iff_getElem?.mpr (by simp [hk]), hk⟩
-- the element a fold keeps when it replaces the current best by a strictly better one, for any strict order (``<`` on
-- lists, a key, a lexicographic pair): it is the start or a member, and nothing is strictly better (he_129, advanced_71)
theorem foldl_select_inv {α : Type} (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c) (l : List α) :
    ∀ (b : α) (S : List α), b ∈ S → (∀ y ∈ S, ¬ lt y b) →
    l.foldl (fun b c => if lt c b then c else b) b ∈ S ++ l ∧
    ∀ y ∈ S ++ l, ¬ lt y (l.foldl (fun b c => if lt c b then c else b) b) := by
  induction l with
  | nil => intro b S hb hS; simpa using ⟨hb, hS⟩
  | cons a t ih =>
    intro b S hb hS
    simp only [List.foldl_cons]
    have key : (if lt a b then a else b) ∈ S ++ [a] ∧ ∀ y ∈ S ++ [a], ¬ lt y (if lt a b then a else b) := by
      split
      · refine ⟨by simp, ?_⟩
        intro y hy hya
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hS y hy (htrans _ _ _ hya ‹lt a b›)
        · exact hirr _ hya
      · refine ⟨by simp [hb], ?_⟩
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hS y hy
        · assumption
    have := ih _ (S ++ [a]) key.1 key.2
    simpa [List.append_assoc] using this

theorem foldl_select_facts {α : Type} (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c) (l : List α) (b : α) :
    l.foldl (fun b c => if lt c b then c else b) b ∈ b :: l ∧
    ∀ y ∈ b :: l, ¬ lt y (l.foldl (fun b c => if lt c b then c else b) b) := by
  have := foldl_select_inv lt hirr htrans l b [b] (by simp) (by simp [hirr]); simpa using this

-- the head of a merge-sorted non-empty list is a member below every member, for a transitive total comparison (a
-- Bool ``le``: ``decide (len < len' ∨ len = len' ∧ a ≤ b)``; gpt-5.4 on Verina advanced_71, issue #2)
theorem mergeSort_head_facts {α : Type} [Inhabited α] (le : α → α → Bool) (l : List α) (h : l ≠ [])
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (htotal : ∀ a b, (le a b || le b a) = true) :
    (l.mergeSort le)[0]! ∈ l ∧ ∀ x ∈ l, le (l.mergeSort le)[0]! x = true := by
  have hp := List.mergeSort_perm l le
  have hs := List.pairwise_mergeSort htrans htotal l
  cases hm : l.mergeSort le with
  | nil => exact absurd (List.Perm.eq_nil (hm ▸ hp).symm) h
  | cons a t =>
    rw [hm] at hp hs
    simp only [List.getElem!_cons_zero]
    refine ⟨hp.subset (List.mem_cons_self ..), fun x hx => ?_⟩
    rcases List.mem_cons.mp (hp.symm.subset hx) with rfl | hx'
    · simpa using htotal x x
    · exact List.rel_of_pairwise_cons hs hx'

-- rounding half away from zero meets "nearest, ties away from zero" (he_099, issue #9)
theorem round_half_away (q : ℚ) :
    |q - (((if q ≥ 0 then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋ : ℤ)) : ℚ)| < 1 / 2 ∨
    (|q - (((if q ≥ 0 then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋ : ℤ)) : ℚ)| = 1 / 2 ∧
      |q| < |(((if q ≥ 0 then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋ : ℤ)) : ℚ)|) := by
  split_ifs with h
  · have h1 := Int.floor_le (q + 1 / 2)
    have h2 := Int.lt_floor_add_one (q + 1 / 2)
    rcases lt_or_eq_of_le h1 with h3 | h3
    · left; rw [abs_lt]; constructor <;> linarith
    · right; constructor
      · rw [abs_eq (by norm_num)]; right; linarith
      · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; linarith
  · push_neg at h
    have h1 := Int.floor_le (-q + 1 / 2)
    have h2 := Int.lt_floor_add_one (-q + 1 / 2)
    push_cast
    rcases lt_or_eq_of_le h1 with h3 | h3
    · left; rw [abs_lt]; constructor <;> linarith
    · right; constructor
      · rw [abs_eq (by norm_num)]; left; linarith
      · rw [abs_of_neg h, abs_of_nonpos (by linarith)]; linarith
-- the square root rounded to hundredths through the integer square root of ⌊40000·A⌋ (he_071, issue #9)
theorem round_sqrt_hundredths (A : ℚ) (hA : 0 ≤ A) :
    ((((Nat.sqrt ⌊40000 * A⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) ≥ 0 ∧
    (((((Nat.sqrt ⌊40000 * A⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) * 100).den = 1 ∧
    (((((Nat.sqrt ⌊40000 * A⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) < 1 / 200 ∨
      (((((Nat.sqrt ⌊40000 * A⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) - 1 / 200) ^ 2 ≤ A) ∧
    A ≤ (((((Nat.sqrt ⌊40000 * A⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) + 1 / 200) ^ 2 := by
  have hN0 : (0:ℚ) ≤ 40000 * A := by positivity
  have hfl := Nat.floor_le hN0
  have hfl2 := Nat.lt_floor_add_one (40000 * A)
  generalize ⌊40000 * A⌋₊ = N at hfl hfl2 ⊢
  have hs1 := Nat.sqrt_le' N
  have hs2 := Nat.lt_succ_sqrt' N
  generalize Nat.sqrt N = s at hs1 hs2 ⊢
  have hk1 : 2 * ((s + 1) / 2) ≤ s + 1 := by omega
  have hk2 : s ≤ 2 * ((s + 1) / 2) := by omega
  generalize (s + 1) / 2 = k at hk1 hk2 ⊢
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ (by norm_num)]; simp
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · left; norm_num
    · right
      have h1 : (2 * k - 1) ^ 2 ≤ N := (Nat.pow_le_pow_left (by omega) 2).trans hs1
      have h1q : ((2 * k - 1 : ℕ) : ℚ) ^ 2 ≤ (N : ℚ) := by exact_mod_cast h1
      have h2 : ((2 * k - 1 : ℕ) : ℚ) = 2 * (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h2] at h1q
      have e : ((k:ℚ) / 100 - 1 / 200) ^ 2 = (2 * (k:ℚ) - 1) ^ 2 / 40000 := by ring
      rw [e, div_le_iff₀ (by norm_num)]; linarith
  · have h1 : (s + 1) ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : N + 1 ≤ (s + 1) ^ 2 := by simpa [Nat.succ_eq_add_one] using hs2
    have h4 : ((N : ℚ) + 1) ≤ (2 * (k : ℚ) + 1) ^ 2 := by exact_mod_cast h3.trans h1
    have e : ((k:ℚ) / 100 + 1 / 200) ^ 2 = (2 * (k:ℚ) + 1) ^ 2 / 40000 := by ring
    rw [e, le_div_iff₀ (by norm_num)]; linarith
-- the least divisor ≥ 2 is prime; a number with no factor below d is ≥ d; factors of n / d divide n (he_025)
theorem prime_of_least_divisor (d n : ℕ) (h2 : 2 ≤ d) (hd : d ∣ n)
    (hmin : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) : Nat.Prime d := by
  rw [Nat.prime_def_lt']
  exact ⟨h2, fun m hm hmd hdvd => hmin m hm hmd (Nat.dvd_trans hdvd hd)⟩
theorem ge_of_no_small_factor (m d : ℕ) (hm : 2 ≤ m) (h : ∀ k, 2 ≤ k → k < d → ¬ k ∣ m) : d ≤ m := by
  by_contra hlt; exact h m hm (by omega) (dvd_refl m)
theorem dvd_of_dvd_div' (k n d : ℕ) (hd : d ∣ n) (h : k ∣ n / d) : k ∣ n :=
  Nat.dvd_trans h (Nat.div_dvd_of_dvd hd)

-- dividing out a prime p while p ∣ n leaves n / p ^ v_p(n); folding it over distinct primes down to 1 shows n is the
-- product of their powers (Verina advanced_10; stated for any function with the divide-out equations, issue #8)
theorem divide_out_eq (f : ℕ → ℕ → ℕ)
    (h1 : ∀ n p, p > 1 → n > 0 → n % p = 0 → f n p = f (n / p) p)
    (h2 : ∀ n p, p > 1 → n > 0 → ¬ n % p = 0 → f n p = n) :
    ∀ (p : ℕ), p.Prime → ∀ (n : ℕ), 0 < n → f n p = n / p ^ (padicValNat p n) := by
  intro p hp n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hp1 : p > 1 := hp.one_lt
    haveI := Fact.mk hp
    by_cases hd : n % p = 0
    · rw [h1 n p hp1 hn hd]
      have hdv : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have hlt : n / p < n := Nat.div_lt_self hn hp1
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdv) (by omega)
      rw [ih (n / p) hlt hpos]
      have hv : padicValNat p n = padicValNat p (n / p) + 1 := by
        have e : n = p * (n / p) := (Nat.mul_div_cancel' hdv).symm
        conv_lhs => rw [e]
        rw [padicValNat.mul (by omega) (by omega), padicValNat_self]; omega
      rw [hv, pow_succ', Nat.div_div_eq_div_mul]
    · rw [h2 n p hp1 hn hd]
      have : padicValNat p n = 0 := padicValNat.eq_zero_of_not_dvd (by
        intro h; exact hd (Nat.mod_eq_zero_of_dvd h))
      simp [this]
theorem foldl_mul_pow_start (l : List (ℕ × ℕ)) (a : ℕ) :
    l.foldl (fun acc (x : ℕ × ℕ) => acc * x.1 ^ x.2) a = a * l.foldl (fun acc (x : ℕ × ℕ) => acc * x.1 ^ x.2) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih => simp only [List.foldl_cons]; rw [ih (a * x.1 ^ x.2), ih (1 * x.1 ^ x.2)]; ring
theorem divide_out_fold (f : ℕ → ℕ → ℕ)
    (h1 : ∀ n p, p > 1 → n > 0 → n % p = 0 → f n p = f (n / p) p)
    (h2 : ∀ n p, p > 1 → n > 0 → ¬ n % p = 0 → f n p = n) :
    ∀ (ps : List ℕ) (n : ℕ), 0 < n → (∀ p ∈ ps, p.Prime) → ps.Nodup → ps.foldl f n = 1 →
      n = (ps.map (fun p => (p, padicValNat p n))).foldl (fun acc (x : ℕ × ℕ) => acc * x.1 ^ x.2) 1 := by
  intro ps
  induction ps with
  | nil => intro n hn _ _ h; simp at h ⊢; exact h
  | cons p qs ih =>
    intro n hn hprime hnd h
    have hp : p.Prime := hprime p List.mem_cons_self
    have hqs : ∀ q ∈ qs, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    have hnd' := List.nodup_cons.mp hnd
    haveI := Fact.mk hp
    have hdiv : p ^ padicValNat p n * f n p = n := by
      rw [divide_out_eq f h1 h2 p hp n hn]; exact Nat.mul_div_cancel' pow_padicValNat_dvd
    have hn' : 0 < f n p := by
      rcases Nat.eq_zero_or_pos (f n p) with h0 | h0
      · rw [h0] at hdiv; omega
      · exact h0
    have hfold : qs.foldl f (f n p) = 1 := by simpa [List.foldl_cons] using h
    have hh := ih (f n p) hn' hqs hnd'.2 hfold
    have hval : ∀ q ∈ qs, padicValNat q (f n p) = padicValNat q n := by
      intro q hq
      haveI := Fact.mk (hqs q hq)
      have hqp : q ≠ p := fun e => hnd'.1 (e ▸ hq)
      have : padicValNat q n = padicValNat q (p ^ padicValNat p n) + padicValNat q (f n p) := by
        conv_lhs => rw [← hdiv]
        exact padicValNat.mul (pow_ne_zero _ hp.ne_zero) (by omega)
      rw [this, padicValNat.pow p (padicValNat p n), padicValNat_primes hqp]; simp
    have hmap : (qs.map (fun q => (q, padicValNat q n))) = (qs.map (fun q => (q, padicValNat q (f n p)))) :=
      List.map_congr_left (fun q hq => by rw [hval q hq])
    simp only [List.map_cons, List.foldl_cons]
    rw [hmap, foldl_mul_pow_start, ← hh]
    simp only [one_mul]
    exact hdiv.symm

/-- `n.factorization p` is `padicValNat p n` for every prime of the list (GPT-5.4 writes the former; Verina advanced_10) -/
theorem map_factorization_eq_padic (ps : List ℕ) (h : ∀ p ∈ ps, p.Prime) (n : ℕ) :
    ps.map (fun p => (p, n.factorization p)) = ps.map (fun p => (p, padicValNat p n)) :=
  List.map_congr_left (fun p hp => by rw [Nat.factorization_def n (h p hp)])

/-- the first index below `n` where `p` holds, found by `find?` on `List.range n` (Verina advanced_52: the fewest
operations), when one exists -/
theorem find_range_first (p : ℕ → Bool) (n d : ℕ) (h : ∃ j < n, p j = true) :
    p (((List.range n).find? p).getD d) = true ∧ (∀ j < ((List.range n).find? p).getD d, p j = false) ∧
      ((List.range n).find? p).getD d < n := by
  obtain ⟨j, hj, hpj⟩ := h
  have hne : (List.range n).find? p ≠ none := by
    intro hn
    rw [List.find?_eq_none] at hn
    exact absurd hpj (by simpa using hn j (List.mem_range.mpr hj))
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  rw [hb]
  simp only [Option.getD_some]
  obtain ⟨hpb, as, bs, heq, has⟩ := List.find?_eq_some_iff_append.mp hb
  have hbmem : b ∈ List.range n := List.mem_of_find?_eq_some hb
  have hbn := List.mem_range.mp hbmem
  refine ⟨hpb, ?_, hbn⟩
  intro i hi
  have hpw : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
  rw [heq] at hpw
  have himem : i ∈ as ++ b :: bs := heq ▸ List.mem_range.mpr (by omega)
  rcases List.mem_append.mp himem with h1 | h1
  · simpa using has i h1
  · rcases List.mem_cons.mp h1 with h2 | h2
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 i h2
      omega

open Lean in
/-- the `(p, n, d)` of every `(List.find? p (List.range n)).getD d` in `s` -/
partial def collectFindRange (s : Expr) (acc : Array (Expr × Expr × Expr)) : Array (Expr × Expr × Expr) :=
  let acc := if s.isAppOfArity ``Option.getD 3 then
      let o := s.appFn!.appArg!
      if o.isAppOfArity ``List.find? 3 && (o.getArg! 2).isAppOfArity ``List.range 1 then
        acc.push (o.getArg! 1, (o.getArg! 2).getArg! 0, s.appArg!) else acc
    else acc
  match s with
  | .app f a => Refine.collectFindRange a (Refine.collectFindRange f acc)
  | .lam _ t b _ => Refine.collectFindRange b (Refine.collectFindRange t acc)
  | .forallE _ t b _ => Refine.collectFindRange b (Refine.collectFindRange t acc)
  | .letE _ t v b _ => Refine.collectFindRange b (Refine.collectFindRange v (Refine.collectFindRange t acc))
  | .mdata _ b => Refine.collectFindRange b acc
  | .proj _ _ b => Refine.collectFindRange b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- for every `(List.find? p (List.range n)).getD d` in the goal or the hypotheses, add `hfind : Refine.find_range_first p n d` -/
elab "find_range_facts" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut found : Array (Expr × Expr × Expr) := Refine.collectFindRange (← instantiateMVars (← goal.getType)) #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then found := Refine.collectFindRange (← instantiateMVars d.type) found
  -- each search once, outer ones first (an inner search's bound or predicate contains the outer result): `hfind0`,
  -- `hfind1`, ... in that order, and `hfind` for the innermost
  let mut uniq : Array (Expr × Expr × Expr) := #[]
  for (p, n, d) in found do
    if p.hasLooseBVars || n.hasLooseBVars || d.hasLooseBVars then continue
    if uniq.any (fun (p', n', d') => p' == p && n' == n && d' == d) then continue
    uniq := uniq.push (p, n, d)
  uniq := uniq.qsort (fun a b => a.1.approxDepth + a.2.1.approxDepth < b.1.approxDepth + b.2.1.approxDepth)
  let mut k := 0
  for (p, n, d) in uniq do
    let ps ← Term.exprToSyntax p
    let ns ← Term.exprToSyntax n
    let ds ← Term.exprToSyntax d
    evalTactic (← `(tactic| have $(mkIdent (Name.mkSimple s!"hfind{k}")) := Refine.find_range_first $ps $ns $ds))
    evalTactic (← `(tactic| have $(mkIdent `hfind) := Refine.find_range_first $ps $ns $ds))
    k := k + 1

/-- membership in `l.drop m` by index, with `l[k]!` (simp normal form for "pairs (i, j) with j > i" written with `drop`) -/
theorem mem_drop_bang {α : Type} [Inhabited α] (l : List α) (m : Nat) (y : α) :
    y ∈ l.drop m ↔ ∃ k, m ≤ k ∧ k < l.length ∧ l[k]! = y := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [List.length_drop] at hk
    exact ⟨m + k, by omega, by omega, by rw [getElem!_pos l (m + k) (by omega)]; simp [List.getElem_drop]⟩
  · rintro ⟨k, h1, h2, rfl⟩
    exact ⟨k - m, by simp; omega, by rw [getElem!_pos l k h2]; simp [List.getElem_drop]; congr 1; omega⟩

/-- a 2-D array with rows of equal size (`Pairwise (size = size)`), no entry of which equals `key` at an index pair
`(i, j)` with `j < a[0]!.size`: then no row contains `key` (Verina basic_90, "not found" case of a 2-D search) -/
theorem all_all_ne_of_no_index {α : Type} [Inhabited α] [DecidableEq α] (a : Array (Array α)) (key : α)
    (hsz : List.Pairwise (fun x y => x.size = y.size) a.toList) (h0 : 0 < a.size)
    (h : ¬ ∃ i, i < a.size ∧ ∃ j, j < a[0]!.size ∧ (a[i]!)[j]! = key) :
    a.all (fun x => x.all (fun e => e ≠ key)) = true := by
  rw [Array.all_eq_true]; intro i hi
  rw [Array.all_eq_true]; intro j hj
  simp only [ne_eq, decide_eq_true_eq]
  intro he
  apply h
  refine ⟨i, hi, j, ?_, ?_⟩
  · rw [getElem!_pos a 0 h0]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hj
    · have := List.pairwise_iff_getElem.mp hsz 0 i (by simpa using h0) (by simpa using hi) hpos
      simp only [Array.getElem_toList] at this
      omega
  · rw [getElem!_pos a i hi, getElem!_pos a[i] j hj]; exact he

/-- "no earlier i' pairs with anything after it" in the postcondition form of a lexicographically first pair search, from
the plain index statement (Verina basic_102 / advanced_79) -/
theorem zipIdx_take_all_drop {α : Type} [Inhabited α] (l : List α) (i : Nat) (R : α → α → Bool)
    (h : ∀ i' j, i' < i → i' < j → j < l.length → R l[i']! l[j]! = true) :
    ((l.take i).zipIdx.all (fun x => (l.drop (x.2 + 1)).all (fun b => R x.1 b))) = true := by
  rw [List.all_eq_true]
  rintro ⟨a, i'⟩ hm
  rw [List.mem_iff_getElem] at hm
  obtain ⟨n, hn, he⟩ := hm
  simp only [List.length_zipIdx, List.length_take] at hn
  simp only [List.getElem_zipIdx, List.getElem_take, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [List.all_eq_true]
  intro b hb
  rw [Refine.mem_drop_bang] at hb
  obtain ⟨k, h1, h2, rfl⟩ := hb
  have := h n k (by omega) (by omega) h2
  simpa [getElem!_pos l n (by omega)] using this

/-- "no j' strictly between i and j pairs with i" in drop/take form, from the plain index statement -/
theorem drop_take_all {α : Type} [Inhabited α] (l : List α) (i j : Nat) (p : α → Bool)
    (h : ∀ k, i < k → k < j → k < l.length → p l[k]! = true) :
    ((l.drop (i + 1)).take (j - i - 1)).all p = true := by
  rw [List.all_eq_true]
  intro b hb
  have hb' := List.mem_of_mem_take hb
  rw [List.mem_iff_getElem] at hb
  obtain ⟨n, hn, rfl⟩ := hb
  simp only [List.length_take, List.length_drop] at hn
  have := h (i + 1 + n) (by omega) (by omega) (by omega)
  simpa [List.getElem_take, List.getElem_drop, getElem!_pos l (i + 1 + n) (by omega)] using this

/-- the standard enumeration of index pairs i < j < n, in lexicographic order: membership, sortedness, and the first
hit of a search over it (no lexicographically smaller hit; Verina advanced_79) -/
theorem mem_pairs_lt (n i j : Nat) :
    (i, j) ∈ (List.range n).flatMap (fun i => (List.range ((n - i) - 1)).map (fun d => (i, (i + 1) + d))) ↔
      i < j ∧ j < n := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, d, hd, rfl, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨i, by omega, j - i - 1, by omega, rfl, by omega⟩

theorem pairs_lt_sorted (n : Nat) :
    ((List.range n).flatMap (fun i => (List.range ((n - i) - 1)).map (fun d => (i, (i + 1) + d)))).Pairwise
      (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => Or.inr ⟨rfl, by omega⟩)
  · exact List.pairwise_lt_range.imp (fun {a b} h x hx y hy => by
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨d, _, rfl⟩ := hx
      obtain ⟨e, _, rfl⟩ := hy
      exact Or.inl h)

theorem find_pairs_first (n : Nat) (q : Nat × Nat → Bool) (i j : Nat)
    (h : ((List.range n).flatMap (fun i => (List.range ((n - i) - 1)).map (fun d => (i, (i + 1) + d)))).find? q
      = some (i, j)) :
    i < j ∧ j < n ∧ q (i, j) = true ∧
      (∀ i' j', i' < j' → j' < n → (i' < i ∨ (i' = i ∧ j' < j)) → q (i', j') = false) := by
  have hm := List.mem_of_find?_eq_some h
  rw [mem_pairs_lt] at hm
  obtain ⟨hq, as, bs, heq, has⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨hm.1, hm.2, hq, ?_⟩
  intro i' j' h1 h2 hlt
  have hmem := (mem_pairs_lt n i' j').mpr ⟨h1, h2⟩
  have hs := pairs_lt_sorted n
  rw [heq] at hmem hs
  rcases List.mem_append.mp hmem with ha | hb
  · simpa using has _ ha
  · exfalso
    rcases List.mem_cons.mp hb with he | hbs
    · simp only [Prod.mk.injEq] at he; omega
    · have hr := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ hbs
      simp only at hr; omega

/-- the maximum of a non-empty list of naturals is a member and bounds every member -/
theorem max_get_spec (l : List Nat) (h : l ≠ []) : l.max?.get! ∈ l ∧ ∀ x ∈ l, x ≤ l.max?.get! := by
  cases hm : l.max? with
  | none => exact absurd (List.max?_eq_none_iff.mp hm) h
  | some a =>
    simp only [Option.get!_some]
    refine ⟨List.max?_mem hm, fun x hx => ?_⟩
    first
    | exact (List.max?_eq_some_iff'.mp hm).2 x hx
    | (have := List.le_max?_get_of_mem hx; rwa [Option.get_of_eq_some hm] at this)
    | (have := List.le_max?_get_of_mem hx; simp_all)

/-- the lengths `e - s` of the increasing windows `[s, e)` of `nums` (the brute-force enumeration of runs; Verina
advanced_30) -/
theorem mem_windows (nums : List Int) (x : Nat) :
    x ∈ ((List.range nums.length).flatMap (fun start => ((List.range' (start + 1) ((nums.length + 1) - (start + 1))).filter
      (fun stop => (List.range ((stop - start) - 1)).all (fun i => nums[start + i]! < nums[(start + i) + 1]!))).map
      (fun stop => stop - start))) ↔
    ∃ s e, s < e ∧ e ≤ nums.length ∧ (∀ i, i < e - s - 1 → nums[s + i]! < nums[s + i + 1]!) ∧ x = e - s := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.mem_range'_1, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, e, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨s, e, by omega, by omega, fun i hi => h3 i (by omega), rfl⟩
  · rintro ⟨s, e, h1, h2, h3, rfl⟩
    exact ⟨s, by omega, e, ⟨⟨by omega, by omega⟩, fun i hi => h3 i (by omega)⟩, rfl⟩

/-- the first repeated element: if `l.take i` has no repeats and `l[i]` occurs in it, the second occurrence of `l[i]`
(the first index `j` holding it with `j ≠ idxOf`) is `i` (Verina basic_27, `zipIdx.findIdx` form) -/
theorem second_occ_findIdx {α : Type} [DecidableEq α] [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length)
    (hnd : List.Pairwise (fun a b => a ≠ b) (l.take i)) (hmem : l[i]! ∈ l.take i)
    (p : α × Nat → Bool) (hp : ∀ x j, p (x, j) = decide (x = l[i]! ∧ j ≠ l.idxOf l[i]!)) :
    l.zipIdx.findIdx p = i := by
  have hci : l[i]! = l[i] := getElem!_pos l i hi
  obtain ⟨j0, hj0, hj0e⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_take] at hj0
  replace hj0 : j0 < i := by omega
  rw [List.getElem_take] at hj0e
  have huniq : ∀ a b, a < i → b < i → l[a]! = l[b]! → a = b := by
    intro a b ha hb hab
    rw [getElem!_pos l a (by omega), getElem!_pos l b (by omega)] at hab
    by_contra hne
    rw [List.pairwise_iff_getElem] at hnd
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hnd a b (by simp; omega) (by simp; omega) h (by simpa [List.getElem_take] using hab)
    · exact hnd b a (by simp; omega) (by simp; omega) h (by simpa [List.getElem_take] using hab.symm)
  have hlt : l.idxOf l[i]! < l.length := List.idxOf_lt_length_of_mem (List.mem_of_mem_take hmem)
  have hget : l[l.idxOf l[i]!] = l[i]! := List.getElem_idxOf hlt
  have hle : l.idxOf l[i]! ≤ j0 := by
    by_contra h
    push_neg at h
    have := List.not_of_lt_findIdx (p := (· == l[i]!)) (xs := l) (i := j0) h
    simp [hj0e, hci] at this
  have hidx : l.idxOf l[i]! = j0 := by
    apply huniq _ _ (by omega) hj0
    rw [getElem!_pos l _ hlt, hget, getElem!_pos l j0 (by omega), hj0e, hci]
  rw [List.findIdx_eq (by simpa using hi)]
  simp only [List.getElem_zipIdx, hp, Nat.zero_add, decide_eq_true_eq]
  refine ⟨⟨hci.symm, by omega⟩, fun j hj => ?_⟩
  simp only [decide_eq_false_iff_not, not_and, not_not]
  intro hjc
  rw [hidx]
  apply huniq j j0 hj hj0
  rw [getElem!_pos l j (by omega), hjc, getElem!_pos l j0 (by omega), hj0e]

/-- second occurrence of `v` (`idxOf` plus the next `idxOf` after it): if `v` occurs twice, there are indices
`f < j` holding it, `j` is that second occurrence, and `f` is the first -/
theorem second_occ_spec {α : Type} [DecidableEq α] [Inhabited α] (l : List α) (v : α) (hc : 1 < l.count v) :
    l.idxOf v < l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v ∧
    l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v < l.length ∧
    l[l.idxOf v]! = v ∧ l[l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v]! = v ∧
    (∀ k, k < l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v → k ≠ l.idxOf v → k < l.length → l[k]! ≠ v) := by
  have hmem : v ∈ l := List.count_pos_iff.mp (by omega)
  have hf : l.idxOf v < l.length := List.idxOf_lt_length_of_mem hmem
  have hgf : l[l.idxOf v] = v := List.getElem_idxOf hf
  have hnot : ∀ k (hk : k < l.idxOf v), l[k]'(by omega) ≠ v := by
    intro k hk h
    have := List.not_of_lt_findIdx (p := (· == v)) (xs := l) (i := k) hk
    simp [h] at this
  have htake : (l.take (l.idxOf v)).count v = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hm
    simp only [List.length_take] at hk
    rw [List.getElem_take] at hke
    exact hnot k (by omega) hke
  have hsplit := List.take_append_drop (l.idxOf v + 1) l
  have hcnt : l.count v = (l.take (l.idxOf v + 1)).count v + (l.drop (l.idxOf v + 1)).count v := by
    conv_lhs => rw [← hsplit]
    exact List.count_append ..
  rw [List.take_succ_eq_append_getElem hf, List.count_append, htake, hgf, List.count_singleton_self] at hcnt
  have hdm : v ∈ l.drop (l.idxOf v + 1) := List.count_pos_iff.mp (by omega)
  have hd : (l.drop (l.idxOf v + 1)).idxOf v < (l.drop (l.idxOf v + 1)).length := List.idxOf_lt_length_of_mem hdm
  have hgd : (l.drop (l.idxOf v + 1))[(l.drop (l.idxOf v + 1)).idxOf v] = v := List.getElem_idxOf hd
  rw [List.getElem_drop] at hgd
  simp only [List.length_drop] at hd
  have hnotd : ∀ k (hk : k < (l.drop (l.idxOf v + 1)).idxOf v), l[l.idxOf v + 1 + k]'(by omega) ≠ v := by
    intro k hk h
    have := List.not_of_lt_findIdx (p := (· == v)) (xs := l.drop (l.idxOf v + 1)) (i := k) hk
    simp [h] at this
  refine ⟨by omega, by omega, by rw [getElem!_pos l _ hf, hgf], by rw [getElem!_pos l _ (by omega), hgd], ?_⟩
  intro k hk hne hkl h
  rw [getElem!_pos l k hkl] at h
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact hnot k h1 h
  · obtain ⟨d, rfl⟩ : ∃ d, k = l.idxOf v + 1 + d := ⟨k - (l.idxOf v + 1), by omega⟩
    exact hnotd d (by omega) h

/-- first duplicate: if `l.take i` has no repeats and `l[i]` occurs in it, `l[i]` occurs at least twice, its second
occurrence is `i`, and every value occurring at least twice has its second occurrence at `i` or later (Verina
advanced_12, `secondOccIdx`) -/
theorem first_dup_facts {α : Type} [DecidableEq α] [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length)
    (hnd : List.Pairwise (fun a b => a ≠ b) (l.take i)) (hmem : l[i]! ∈ l.take i)
    (s : α → Nat) (hs : ∀ v, s v = l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v) :
    1 < l.count l[i]! ∧ s l[i]! = i ∧ ∀ y, 1 < l.count y → i ≤ s y := by
  have huniq : ∀ a b, a < i → b < i → l[a]! = l[b]! → a = b := by
    intro a b ha hb hab
    rw [getElem!_pos l a (by omega), getElem!_pos l b (by omega)] at hab
    by_contra hne
    rw [List.pairwise_iff_getElem] at hnd
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hnd a b (by simp; omega) (by simp; omega) h (by simpa [List.getElem_take] using hab)
    · exact hnd b a (by simp; omega) (by simp; omega) h (by simpa [List.getElem_take] using hab.symm)
  have hc : 1 < l.count l[i]! := by
    have hsub := (List.take_sublist (i + 1) l).count_le l[i]!
    rw [List.take_succ_eq_append_getElem hi, ← getElem!_pos l i hi, List.count_append,
      List.count_singleton_self] at hsub
    have hpos := List.count_pos_iff.mpr hmem
    omega
  have hge : ∀ y, 1 < l.count y → i ≤ s y := by
    intro y hy
    obtain ⟨h1, h2, h3, h4, -⟩ := second_occ_spec l y hy
    rw [hs]
    by_contra hlt
    push_neg at hlt
    have := huniq (l.idxOf y) _ (by omega) hlt (by rw [h3, h4])
    omega
  refine ⟨hc, ?_, hge⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := second_occ_spec l l[i]! hc
  have hle := hge _ hc
  rw [hs] at hle ⊢
  obtain ⟨j0, hj0, hj0e⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_take] at hj0
  replace hj0 : j0 < i := by omega
  rw [List.getElem_take] at hj0e
  have hfle : l.idxOf l[i]! ≤ j0 := by
    by_contra h
    push_neg at h
    have := List.not_of_lt_findIdx (p := (· == l[i]!)) (xs := l) (i := j0) h
    simp [hj0e] at this
  by_contra hne
  exact h5 i (by omega) (by omega) hi rfl

/-- the `all` form of a first-duplicate postcondition -/
-- the first repeated element found by `find?` over the indices (`l[i]! ∈ l.take i`): none means no repeats; some k
-- means l[k]! occurs twice and nothing repeats before its second occurrence (Verina basic_27; was task-specific)
theorem pairwise_ne_take_of_no_rep {α : Type} [DecidableEq α] [Inhabited α] (cs : List α) (n : Nat) (hn : n ≤ cs.length)
    (h : ∀ i, i < n → cs[i]! ∉ cs.take i) : List.Pairwise (· ≠ ·) (cs.take n) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_take] at ha hb
  rw [List.getElem_take, List.getElem_take]
  intro heq
  have hbn : b < n := by omega
  apply h b hbn
  rw [getElem!_pos cs b (by omega)]
  rw [← heq]
  exact List.mem_iff_getElem.mpr ⟨a, by simp; omega, by simp⟩
theorem first_rep_none {α : Type} [DecidableEq α] [Inhabited α] (cs : List α)
    (hf : (List.range cs.length).find? (fun i => decide (cs[i]! ∈ cs.take i)) = none) : List.Pairwise (· ≠ ·) cs := by
  have hnone := List.find?_eq_none.mp hf
  have := pairwise_ne_take_of_no_rep cs cs.length (le_refl _) (fun i hi => by
    have := hnone i (List.mem_range.mpr hi)
    simpa using this)
  simpa using this
theorem first_rep_some {α : Type} [DecidableEq α] [Inhabited α] (cs : List α) (k : Nat)
    (hf : (List.range cs.length).find? (fun i => decide (cs[i]! ∈ cs.take i)) = some k) :
    cs.count cs[k]! ≥ 2 ∧
      List.Pairwise (· ≠ ·) (cs.take (cs.zipIdx.findIdx (fun (x, i) => x = cs[k]! && i ≠ cs.idxOf cs[k]!))) := by
  obtain ⟨hp0, k', hk, hki, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
  simp only [List.getElem_range] at hki hbefore
  subst hki
  have hi : k' < cs.length := by simpa using hk
  have hp : cs[k']! ∈ cs.take k' := by simpa using hp0
  have hmin : ∀ j, j < k' → cs[j]! ∉ cs.take j := by
    intro j hj hmem
    have := hbefore j (by omega)
    have h' : decide (cs[j]! ∈ cs.take j) = true := decide_eq_true hmem
    rw [h'] at this
    simp at this
  have hnd := pairwise_ne_take_of_no_rep cs k' (by omega) hmin
  generalize hc : cs[k']! = c at hp ⊢
  have hckk : cs[k'] = c := by rw [← hc, getElem!_pos cs k' hi]
  have hp1 : cs.idxOf c < k' := by
    obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hp
    have hj' : j < k' := by simp at hj; omega
    have hjs : j < cs.length := by omega
    have h1 : cs[j]? = some c := by
      rw [List.getElem?_eq_getElem hjs]; simp at hjc; simp [hjc]
    have := idxOf_le_of_getElem?' cs j c h1
    omega
  have hidx : cs.zipIdx.findIdx (fun (x, i) => x = c && i ≠ cs.idxOf c) = k' := by
    rw [List.findIdx_eq (by simpa using hi)]
    constructor
    · simp only [List.getElem_zipIdx, hckk]
      simp; omega
    · intro j hj
      simp only [List.getElem_zipIdx]
      have hjl : j < cs.length := by omega
      by_cases hcj' : cs[j] = c
      · have hcj : cs[j]? = some c := by rw [List.getElem?_eq_getElem hjl, hcj']
        have hpj : j = cs.idxOf c := by
          rcases lt_trichotomy j (cs.idxOf c) with h | h | h
          · have hle := idxOf_le_of_getElem?' cs j c hcj
            omega
          · exact h
          · exfalso
            have hpl : cs.idxOf c < cs.length := by omega
            have hcp : cs[cs.idxOf c]'hpl = c := List.getElem_idxOf hpl
            have := List.pairwise_iff_getElem.mp hnd (cs.idxOf c) j (by simp; omega) (by simp; omega) h
            simp only [List.getElem_take] at this
            apply this
            rw [hcp, hcj']
        simp [hcj', hpj]
      · simp [hcj']
  have hcount : cs.count c ≥ 2 := by
    have h1 : 0 < (cs.take k').count c := List.count_pos_iff.mpr hp
    have h2 : 0 < (cs.drop k').count c := by
      apply List.count_pos_iff.mpr
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp [hckk]⟩
    have := List.count_append (a := c) (l₁ := cs.take k') (l₂ := cs.drop k')
    rw [List.take_append_drop] at this
    omega
  refine ⟨hcount, ?_⟩
  rw [hidx]; exact hnd
theorem first_dup_all {α : Type} [DecidableEq α] [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length)
    (hnd : List.Pairwise (fun a b => a ≠ b) (l.take i)) (hmem : l[i]! ∈ l.take i)
    (s : α → Nat) (hs : ∀ v, s v = l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v) :
    l.count l[i]! > 1 ∧ l.all (fun y => decide (l.count y = 1 ∨ s l[i]! ≤ s y)) = true := by
  obtain ⟨h1, h2, h3⟩ := first_dup_facts l i hi hnd hmem s hs
  refine ⟨h1, ?_⟩
  rw [List.all_eq_true]
  intro y hy
  have hp := List.count_pos_iff.mpr hy
  simp only [decide_eq_true_eq]
  by_cases h : l.count y = 1
  · exact Or.inl h
  · exact Or.inr (by rw [h2]; exact h3 y (by omega))

/-- `∑ k < m, l[k]!` is the sum of the first `m` entries -/
theorem sum_range_bang (l : List Int) (m : Nat) (hm : m ≤ l.length) :
    ∑ k ∈ Finset.range m, l[k]! = (l.take m).sum := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih (by omega), sum_take_succ_bang l m (by omega)]

/-- a sum over `0..n` read from a rotated start `(s + j) % n` is the plain sum -/
theorem sum_range_rotate (n s : Nat) (hs : s < n) (d : Nat → Int) :
    ∑ j ∈ Finset.range n, d ((s + j) % n) = ∑ j ∈ Finset.range n, d j := by
  have h1 := Finset.sum_range_add (fun j => d ((s + j) % n)) (n - s) s
  have h2 := Finset.sum_range_add d s (n - s)
  rw [show n - s + s = n by omega] at h1
  rw [show s + (n - s) = n by omega] at h2
  rw [h1, h2]
  have hA : ∑ j ∈ Finset.range (n - s), d ((s + j) % n) = ∑ j ∈ Finset.range (n - s), d (s + j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.mod_eq_of_lt (by omega)]
  have hB : ∑ j ∈ Finset.range s, d ((s + (n - s + j)) % n) = ∑ j ∈ Finset.range s, d j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show s + (n - s + j) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hA, hB]
  ring

/-- gas station (Verina advanced_8): the tank after a full round from any start is `gs.sum - cs.sum` -/
theorem circuit_total (gs cs : List Int) (hn : gs.length = cs.length) (s : Nat) (hs : s < gs.length) :
    (List.range gs.length).foldl (fun t j => (t + gs[(s + j) % gs.length]!) - cs[(s + j) % gs.length]!) 0 = gs.sum - cs.sum := by
  have hfold : ∀ m, (List.range m).foldl (fun t j => (t + gs[(s + j) % gs.length]!) - cs[(s + j) % gs.length]!) 0
      = ∑ j ∈ Finset.range m, (gs[(s + j) % gs.length]! - cs[(s + j) % gs.length]!) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
      simp only [List.foldl_cons, List.foldl_nil]
      ring
  rw [hfold, sum_range_rotate gs.length s hs (fun k => gs[k]! - cs[k]!), Finset.sum_sub_distrib,
    sum_range_bang gs _ le_rfl, hn, sum_range_bang cs _ le_rfl, List.take_length, ← hn, List.take_length]

/-- gas station: if the total gas is below the total cost, no start completes the circuit -/
theorem circuit_none (gs cs : List Int) (hn : gs.length = cs.length) (h0 : 0 < gs.length) (hsum : gs.sum < cs.sum) :
    (List.range gs.length).all (fun start => ¬ ((List.range gs.length).all (fun i =>
      let acc := (List.range (i + 1)).foldl (fun t j => let jdx := (start + j) % gs.length; (t + gs[jdx]!) - cs[jdx]!) 0
      acc ≥ 0))) = true := by
  rw [List.all_eq_true]
  intro st hst
  rw [List.mem_range] at hst
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range, not_forall]
  refine ⟨gs.length - 1, by omega, ?_⟩
  rw [show gs.length - 1 + 1 = gs.length by omega, circuit_total gs cs hn st hst]
  simp only [decide_eq_true_eq, not_le]
  omega

/-- association list with unique keys (Verina basic_104): looking up `k` gives `some v` exactly when `(k, v)` is an entry -/
theorem alist_find_some {K V : Type} [DecidableEq K] (l : List (K × V)) (hnd : (l.map Prod.fst).Nodup) (k : K) (v : V) :
    (l.find? (fun p => p.1 == k)).map (·.2) = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨a1, a2⟩ := a
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ha, ht⟩ := hnd
    by_cases h : a1 = k
    · subst h
      have hk : ∀ w, (a1, w) ∉ t := fun w hw => ha (List.mem_map.mpr ⟨_, hw, rfl⟩)
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq, List.mem_cons, Prod.mk.injEq,
        true_and]
      constructor
      · intro e; exact Or.inl e.symm
      · rintro (e | e)
        · exact e.symm
        · exact absurd e (hk v)
    · have hb : (a1 == k) = false := by simpa using h
      simp only [List.find?_cons, hb, List.mem_cons, Prod.mk.injEq]
      rw [ih ht]
      constructor
      · exact Or.inr
      · rintro (⟨e, -⟩ | e)
        · exact absurd e.symm h
        · exact e

/-- looking up `k` gives `none` exactly when no entry has key `k` -/
theorem alist_find_none {K V : Type} [DecidableEq K] (l : List (K × V)) (k : K) :
    (l.find? (fun p => p.1 == k)).map (·.2) = none ↔ ∀ v, (k, v) ∉ l := by
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h v hv; exact absurd (by simp) (h _ hv)
  · intro h x hx; obtain ⟨x1, x2⟩ := x; simp only [beq_iff_eq]; rintro rfl; exact h x2 hx

/-- folding "replace or add" (`ins m k v` = the entries without key `k`, then `(k, v)`) over a list with unique keys:
keys stay unique, and an entry is in the result iff it is in the list, or it was in `m` and its key is not in the list -/
-- updating an association list by another, written as a filter: keys stay unique; the entries are those of l2 and
-- those of l1 whose key is not in l2 (Verina basic_104's derivation; was task-specific)
theorem filter_append_alist_spec {K V : Type} [DecidableEq K] (l1 l2 : List (K × V)) (h1 : (l1.map Prod.fst).Nodup)
    (h2 : (l2.map Prod.fst).Nodup) :
    ((l1.filter (fun p => !(l2.any (fun q => q.1 == p.1))) ++ l2).map Prod.fst).Nodup ∧
    ∀ k v, (k, v) ∈ l1.filter (fun p => !(l2.any (fun q => q.1 == p.1))) ++ l2 ↔ (k, v) ∈ l2 ∨ ((k, v) ∈ l1 ∧ ∀ w, (k, w) ∉ l2) := by
  refine ⟨?_, fun k v => ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h1.sublist (List.Sublist.map _ List.filter_sublist), h2, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hn := (List.mem_filter.mp hp).2
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hb
    have : (l2.any (fun q' => q'.1 == p.1)) = true := List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩
    simp_all
  · simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    constructor
    · rintro (⟨hm, hn⟩ | hm)
      · exact Or.inr ⟨hm, fun w hw => hn _ hw rfl⟩
      · exact Or.inl hm
    · rintro (hm | ⟨hm, hn⟩)
      · exact Or.inr hm
      · refine Or.inl ⟨hm, fun q hq he => ?_⟩
        obtain ⟨a, b⟩ := q
        simp only at he
        subst he
        exact hn b hq
theorem fold_insert_spec {K V M : Type} [DecidableEq K] (E : M → List (K × V)) (ins : M → K → V → M)
    (hins : ∀ m k v, E (ins m k v) = (E m).filter (fun p => ¬(p.1 == k)) ++ [(k, v)])
    (L : List (K × V)) (hL : (L.map Prod.fst).Nodup) (m : M) (hm : ((E m).map Prod.fst).Nodup) :
    ((E (L.foldl (fun acc p => ins acc p.1 p.2) m)).map Prod.fst).Nodup ∧
    ∀ k v, (k, v) ∈ E (L.foldl (fun acc p => ins acc p.1 p.2) m) ↔ (k, v) ∈ L ∨ ((k, v) ∈ E m ∧ ∀ w, (k, w) ∉ L) := by
  induction L generalizing m with
  | nil => simp [hm]
  | cons p L ih =>
    obtain ⟨p1, p2⟩ := p
    rw [List.map_cons, List.nodup_cons] at hL
    obtain ⟨hp, hL⟩ := hL
    have hpL : ∀ w, (p1, w) ∉ L := fun w hw => hp (List.mem_map.mpr ⟨_, hw, rfl⟩)
    have hm' : ((E (ins m p1 p2)).map Prod.fst).Nodup := by
      rw [hins, List.map_append, List.nodup_append]
      refine ⟨(hm.sublist ((List.filter_sublist).map _)), by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_map, List.mem_filter] at ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      obtain ⟨x, ⟨-, hx⟩, rfl⟩ := ha
      subst hb
      simpa using hx
    obtain ⟨ih1, ih2⟩ := ih hL (ins m p1 p2) hm'
    simp only [List.foldl_cons]
    refine ⟨ih1, fun k v => ?_⟩
    rw [ih2, hins, List.mem_append, List.mem_filter, List.mem_singleton]
    simp only [Prod.mk.injEq, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (h | ⟨(⟨h1, h2⟩ | ⟨rfl, rfl⟩), h3⟩)
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · refine Or.inr ⟨h1, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with e | hw
        · exact h2 (Prod.mk.inj e).1
        · exact h3 w hw
      · exact Or.inl List.mem_cons_self
    · rintro (h | ⟨h1, h2⟩)
      · rcases List.mem_cons.mp h with e | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hpL⟩
        · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨h1, fun e => h2 p2 (by rw [e]; exact List.mem_cons_self)⟩,
          fun w hw => h2 w (List.mem_cons_of_mem _ hw)⟩

/-- the first index that is not a first occurrence (`zipIdx.findIdx (j ≠ idxOf x)`) of a list with a repeat: it is in
range, the prefix before it has no repeats, and the element there already occurs in that prefix (Verina basic_27) -/
theorem first_nonfirst_facts {α : Type} [DecidableEq α] [Inhabited α] (l : List α)
    (hnp : ¬ List.Pairwise (fun a b => a ≠ b) l)
    (q : α × Nat → Bool) (hq : ∀ x j, q (x, j) = decide (j ≠ l.idxOf x)) (i : Nat) (hi : i = l.zipIdx.findIdx q) :
    i < l.length ∧ List.Pairwise (fun a b => a ≠ b) (l.take i) ∧ l[i]! ∈ l.take i := by
  subst hi
  -- the first occurrence of a value is at or before any index holding it
  have hmin : ∀ a (ha : a < l.length), l.idxOf l[a] ≤ a := by
    intro a ha
    by_contra h
    push_neg at h
    have := List.not_of_lt_findIdx (p := (· == l[a])) (xs := l) (i := a) h
    simp at this
  have hq' : ∀ j (hj : j < l.zipIdx.length), q (l.zipIdx[j]) = decide (j ≠ l.idxOf (l[j]'(by simpa using hj))) := by
    intro j hj
    rw [List.getElem_zipIdx, Nat.zero_add, hq]
  have hlt : l.zipIdx.findIdx q < l.length := by
    rw [List.pairwise_iff_getElem] at hnp
    push_neg at hnp
    obtain ⟨a, b, ha, hb, hab, he⟩ := hnp
    have hbz : b < l.zipIdx.length := by simpa using hb
    have := List.findIdx_lt_length_of_exists (p := q) (xs := l.zipIdx) ⟨l.zipIdx[b], List.getElem_mem hbz, by
      rw [hq' b hbz, decide_eq_true_eq]
      have := hmin a ha
      rw [he] at this
      omega⟩
    simpa using this
  have hltz : l.zipIdx.findIdx q < l.zipIdx.length := by simpa using hlt
  -- before the index every position is a first occurrence
  have hbefore : ∀ j (hj : j < l.zipIdx.findIdx q), l.idxOf (l[j]'(by omega)) = j := by
    intro j hj
    have := List.not_of_lt_findIdx hj
    rw [hq' j (by omega)] at this
    simp at this
    omega
  have hat : l.zipIdx.findIdx q ≠ l.idxOf l[l.zipIdx.findIdx q] := by
    have := List.findIdx_getElem (w := hltz)
    rw [hq' _ hltz] at this
    simpa using this
  refine ⟨hlt, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab he
    simp only [List.length_take] at ha hb
    simp only [List.getElem_take] at he
    have h1 := hbefore a (by omega)
    have h2 := hbefore b (by omega)
    rw [he] at h1
    omega
  · rw [getElem!_pos l _ hlt]
    have hm := hmin _ hlt
    have hk : l.idxOf l[l.zipIdx.findIdx q] < l.zipIdx.findIdx q := by omega
    have hkl : l.idxOf l[l.zipIdx.findIdx q] < l.length := by omega
    rw [List.mem_iff_getElem]
    refine ⟨l.idxOf l[l.zipIdx.findIdx q], by rw [List.length_take]; omega, ?_⟩
    rw [List.getElem_take]
    exact List.getElem_idxOf hkl

/-- the `if c < b then c else b` fold (minimum under a strict order, ties keep the earlier): nothing seen or folded is below it, and it is the seed or a member (HumanEval he_129) -/
theorem foldl_ifmin_facts {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] (htr : ∀ a b c : α, a < b → b < c → a < c) (hirr : ∀ a : α, ¬ a < a)
    (L : List α) : ∀ (init : α) (seen : List α), (∀ c ∈ seen, ¬ c < init) →
    (∀ c ∈ seen ++ L, ¬ c < L.foldl (fun b c => if c < b then c else b) init) ∧
    (L.foldl (fun b c => if c < b then c else b) init = init ∨ L.foldl (fun b c => if c < b then c else b) init ∈ L) := by
  induction L with
  | nil => intro init seen h; exact ⟨by simpa using h, Or.inl rfl⟩
  | cons x t ih =>
    intro init seen h
    simp only [List.foldl_cons]
    by_cases hx : x < init
    · rw [if_pos hx]
      have h' : ∀ c ∈ seen ++ [x], ¬ c < x := by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · intro hcx; exact h c hc (htr _ _ _ hcx hx)
        · have : c = x := by simpa using hc
          subst this; exact hirr c
      obtain ⟨h1, h2⟩ := ih x (seen ++ [x]) h'
      refine ⟨fun c hc => h1 c (by simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto), ?_⟩
      rcases h2 with h2 | h2
      · right; rw [h2]; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem _ h2
    · rw [if_neg hx]
      have h' : ∀ c ∈ seen ++ [x], ¬ c < init := by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact h c hc
        · have : c = x := by simpa using hc
          subst this; exact hx
      obtain ⟨h1, h2⟩ := ih init (seen ++ [x]) h'
      refine ⟨fun c hc => h1 c (by simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto), ?_⟩
      rcases h2 with h2 | h2
      · left; exact h2
      · right; exact List.mem_cons_of_mem _ h2

/-- the `if c < b then c else b` fold from the head of a nonempty list: a member, and nothing in the list is below it -/
theorem foldl_ifmin_head {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] [Inhabited α] (htr : ∀ a b c : α, a < b → b < c → a < c)
    (hirr : ∀ a : α, ¬ a < a) (L : List α) (hne : L ≠ []) :
    L.foldl (fun b c => if c < b then c else b) L.head! ∈ L ∧
    ∀ c ∈ L, ¬ c < L.foldl (fun b c => if c < b then c else b) L.head! := by
  obtain ⟨h1, h2⟩ := foldl_ifmin_facts htr hirr L L.head! [] (by simp)
  refine ⟨?_, fun c hc => h1 c (by simpa using hc)⟩
  rcases h2 with h2 | h2
  · rw [h2]; cases L with
    | nil => exact absurd rfl hne
    | cons a t => exact List.mem_cons_self
  · exact h2

/-- most frequent items with their counts (dedup, filter by the maximal count, pair with the count) -/
theorem mode_pairs_spec {α : Type} [DecidableEq α] (ws : List α) (best : Nat)
    (hle : ∀ w ∈ ws, ws.count w ≤ best) (hatt : best = 0 ∨ ∃ v ∈ ws, ws.count v = best) :
    (ws = [] → (ws.dedup.filter (fun w => ws.count w == best)).map (fun w => (w, ws.count w)) = []) ∧
    (ws ≠ [] → (∀ p ∈ (ws.dedup.filter (fun w => ws.count w == best)).map (fun w => (w, ws.count w)),
        p.1 ∈ ws ∧ p.2 = ws.count p.1 ∧ ∀ w ∈ ws, ws.count w ≤ p.2) ∧
      (∀ w ∈ ws, (∀ v ∈ ws, ws.count v ≤ ws.count w) →
        ∃ p ∈ (ws.dedup.filter (fun w => ws.count w == best)).map (fun w => (w, ws.count w)), p.1 = w) ∧
      (((ws.dedup.filter (fun w => ws.count w == best)).map (fun w => (w, ws.count w))).map Prod.fst).Nodup) := by
  refine ⟨fun h => by subst h; simp, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro p hp
    simp only [List.mem_map, List.mem_filter, List.mem_dedup, beq_iff_eq] at hp
    obtain ⟨w, ⟨hw, hc⟩, rfl⟩ := hp
    exact ⟨hw, rfl, fun v hv => hc ▸ hle v hv⟩
  · intro w hw hmax
    refine ⟨(w, ws.count w), ?_, rfl⟩
    simp only [List.mem_map, List.mem_filter, List.mem_dedup, beq_iff_eq]
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    apply le_antisymm (hle w hw)
    rcases hatt with h0 | ⟨v, hv, hvb⟩
    · omega
    · rw [← hvb]; exact hmax v hv
  · rw [List.map_map]
    have : (Prod.fst ∘ fun w => (w, ws.count w)) = id := rfl
    rw [this, List.map_id]
    exact (List.nodup_dedup ws).filter _

theorem count_le_foldl_max {α : Type} [DecidableEq α] (ws : List α) :
    (∀ w ∈ ws, ws.count w ≤ (ws.map (fun w => ws.count w)).foldl max 0) ∧
    ((ws.map (fun w => ws.count w)).foldl max 0 = 0 ∨ ∃ v ∈ ws, ws.count v = (ws.map (fun w => ws.count w)).foldl max 0) := by
  obtain ⟨h1, -, h3⟩ := foldl_max_facts (ws.map (fun w => ws.count w)) 0
  refine ⟨fun w hw => h3 _ (List.mem_map_of_mem hw), ?_⟩
  rcases h1 with h | h
  · exact Or.inl h
  · right; obtain ⟨v, hv, he⟩ := List.mem_map.mp h; exact ⟨v, hv, he⟩

/-- splitting a balanced bracket sequence into minimal balanced groups (open o, close c): the scan keeps finished groups and the open current group whose nonempty prefixes have more o than c; closing when the counts meet, the exit (current group empty) (HumanEval he_001) -/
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

/-- q is the nearest integer r (ties away from zero) when q is within 1/2 of r, with the tie on the side away from 0 (HumanEval he_099) -/

theorem round_nearest_of (q : ℚ) (r : ℤ) (hlo : (r : ℚ) - 1 / 2 ≤ q) (hhi : q ≤ (r : ℚ) + 1 / 2)
    (htlo : q = (r : ℚ) - 1 / 2 → (0 : ℚ) < r) (hthi : q = (r : ℚ) + 1 / 2 → (r : ℚ) < 0) :
    |q - (r : ℚ)| < 1 / 2 ∨ (|q - (r : ℚ)| = 1 / 2 ∧ |q| < |(r : ℚ)|) := by
  rcases lt_or_eq_of_le hlo with hlo | hlo <;> rcases lt_or_eq_of_le hhi with hhi | hhi
  · left; rw [abs_lt]; constructor <;> linarith
  · right; have hr := hthi hhi
    have hr' : r < 0 := by exact_mod_cast hr
    have hr1 : (r : ℚ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    refine ⟨by rw [hhi]; norm_num, ?_⟩
    rw [abs_of_neg hr]; rcases abs_cases q with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  · right; have hr := htlo hlo.symm
    have hr' : 0 < r := by exact_mod_cast hr
    have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    refine ⟨by rw [← hlo]; norm_num, ?_⟩
    rw [abs_of_pos hr]; rcases abs_cases q with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  · exfalso; linarith

-- the engine's closer: floor facts for every ⌊X⌋₊, then the bounds by linarith

/-- most frequent items with counts, any filter predicate equivalent to "count = best" (he_111, `max(...)` form) -/

theorem mode_pairs_gen {α : Type} [DecidableEq α] (ws : List α) (best : Nat) (p : α → Bool)
    (hp : ∀ w, p w = true ↔ ws.count w = best)
    (hle : ∀ w ∈ ws, ws.count w ≤ best) (hatt : best = 0 ∨ ∃ v ∈ ws, ws.count v = best) :
    (ws = [] → (ws.dedup.filter p).map (fun w => (w, ws.count w)) = []) ∧
    (ws ≠ [] → (∀ q ∈ (ws.dedup.filter p).map (fun w => (w, ws.count w)),
        q.1 ∈ ws ∧ q.2 = ws.count q.1 ∧ ∀ w ∈ ws, ws.count w ≤ q.2) ∧
      (∀ w ∈ ws, (∀ v ∈ ws, ws.count v ≤ ws.count w) →
        ∃ q ∈ (ws.dedup.filter p).map (fun w => (w, ws.count w)), q.1 = w) ∧
      (((ws.dedup.filter p).map (fun w => (w, ws.count w))).map Prod.fst).Nodup) := by
  have hf : ws.dedup.filter p = ws.dedup.filter (fun w => ws.count w == best) := by
    apply List.filter_congr; intro w _; rw [Bool.eq_iff_iff, hp, beq_iff_eq]
  rw [hf]; exact Refine.mode_pairs_spec ws best hle hatt

theorem count_le_max_get {α : Type} [DecidableEq α] (ws : List α) :
    (∀ w ∈ ws, ws.count w ≤ (ws.map (fun w => ws.count w)).max?.get!) ∧
    ((ws.map (fun w => ws.count w)).max?.get! = 0 ∨
      ∃ v ∈ ws, ws.count v = (ws.map (fun w => ws.count w)).max?.get!) := by
  by_cases h : ws = []
  · subst h; simp
  · have hne : ws.map (fun w => ws.count w) ≠ [] := by simpa using h
    obtain ⟨hm, hle⟩ := Refine.max_get_spec _ hne
    refine ⟨fun w hw => hle _ (List.mem_map_of_mem hw), Or.inr ?_⟩
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
    exact ⟨v, hv, he⟩

/-- a slice ending at i extended by l[i]; the Kadane step for the least slice sum (HumanEval he_114) -/

theorem slice_sum_succ (l : List ℤ) (s i : ℕ) (hs : s ≤ i) (hi : i < l.length) :
    ((l.drop s).take (i + 1 - s)).sum = ((l.drop s).take (i - s)).sum + l[i]! := by
  have hlen : i - s < (l.drop s).length := by rw [List.length_drop]; omega
  have e : i + 1 - s = i - s + 1 := by omega
  rw [e, Refine.take_succ_bang (l.drop s) (i - s) hlen, List.sum_append, List.sum_singleton]
  congr 1
  have h1 : i - s < (l.drop s).length := hlen
  rw [getElem!_pos (l.drop s) (i - s) h1, getElem!_pos l i hi, List.getElem_drop]
  congr 1; omega

theorem kadane_min_step (l : List ℤ) (i : ℕ) (curr best : ℤ) (hi : i < l.length)
    (hc1 : ∃ s, s < i ∧ ((l.drop s).take (i - s)).sum = curr)
    (hc2 : ∀ s, s < i → curr ≤ ((l.drop s).take (i - s)).sum)
    (hb1 : ∃ j, j ≤ i ∧ ∃ s, s < j ∧ ((l.drop s).take (j - s)).sum = best)
    (hb2 : ∀ j, j ≤ i → ∀ s, s < j → best ≤ ((l.drop s).take (j - s)).sum) :
    (∃ s, s < i + 1 ∧ ((l.drop s).take (i + 1 - s)).sum = min l[i]! (curr + l[i]!)) ∧
    (∀ s, s < i + 1 → min l[i]! (curr + l[i]!) ≤ ((l.drop s).take (i + 1 - s)).sum) ∧
    (∃ j, j ≤ i + 1 ∧ ∃ s, s < j ∧ ((l.drop s).take (j - s)).sum = min best (min l[i]! (curr + l[i]!))) ∧
    (∀ j, j ≤ i + 1 → ∀ s, s < j → min best (min l[i]! (curr + l[i]!)) ≤ ((l.drop s).take (j - s)).sum) := by
  have hself : ((l.drop i).take (i + 1 - i)).sum = l[i]! := by
    rw [slice_sum_succ l i i le_rfl hi]; simp
  have hc1' : ∃ s, s < i + 1 ∧ ((l.drop s).take (i + 1 - s)).sum = min l[i]! (curr + l[i]!) := by
    rcases le_total l[i]! (curr + l[i]!) with h | h
    · exact ⟨i, by omega, by rw [hself, min_eq_left h]⟩
    · obtain ⟨s, hs, hsum⟩ := hc1
      exact ⟨s, by omega, by rw [slice_sum_succ l s i (by omega) hi, hsum, min_eq_right h]⟩
  have hc2' : ∀ s, s < i + 1 → min l[i]! (curr + l[i]!) ≤ ((l.drop s).take (i + 1 - s)).sum := by
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
    · rw [slice_sum_succ l s i (by omega) hi]
      exact le_trans (min_le_right _ _) (by linarith [hc2 s hs])
    · subst hs; rw [hself]; exact min_le_left _ _
  refine ⟨hc1', hc2', ?_, ?_⟩
  · rcases le_total best (min l[i]! (curr + l[i]!)) with h | h
    · obtain ⟨j, hj, s, hs, hsum⟩ := hb1
      exact ⟨j, by omega, s, hs, by rw [hsum, min_eq_left h]⟩
    · obtain ⟨s, hs, hsum⟩ := hc1'
      exact ⟨i + 1, le_rfl, s, hs, by rw [hsum, min_eq_right h]⟩
  · intro j hj s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hj | hj
    · exact le_trans (min_le_left _ _) (hb2 j (by omega) s hs)
    · subst hj; exact le_trans (min_le_right _ _) (hc2' s hs)

/-- one step of trial division when `d ∣ rem` (he_025, GPT-5.4's design): the invariant "factors found so far are prime,
sorted, at most `d`; no `k` in `[2, d)` divides `rem`" carries over to `(d, rem / d, fs ++ [d])`, and the remainder left
is 1, a prime, or at least `d * d` -/
theorem trial_div_step (n d rem : ℕ) (fs : List ℕ)
    (h1 : fs.prod * rem = n) (h2 : ∀ p ∈ fs, Nat.Prime p)
    (h3 : ∀ i, i < fs.length - 1 → fs[i]! ≤ fs[i + 1]!) (h4 : d ≥ 2) (h5 : ∀ p ∈ fs, p ≤ d)
    (h8 : ∀ k, 2 ≤ k → k < d → ¬ k ∣ rem) (hg : d * d ≤ rem) (hdv : d ∣ rem) :
    ((fs ++ [d]).prod * (rem / d) = n) ∧ (∀ p ∈ fs ++ [d], Nat.Prime p) ∧
    (∀ i, i < (fs ++ [d]).length - 1 → (fs ++ [d])[i]! ≤ (fs ++ [d])[i + 1]!) ∧ (d ≥ 2) ∧
    (∀ p ∈ fs ++ [d], p ≤ d) ∧ (rem / d ≠ 1 → ∀ p ∈ fs ++ [d], p ≤ rem / d) ∧
    (rem / d = 1 ∨ Nat.Prime (rem / d) ∨ d * d ≤ rem / d) ∧
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ rem / d) ∧ (rem / d - d < rem - d) := by
  have hq : d ≤ rem / d := (Nat.le_div_iff_mul_le (by omega)).mpr hg
  have hqd : rem / d ∣ rem := Nat.div_dvd_of_dvd hdv
  have hnq : ∀ k, 2 ≤ k → k < d → ¬ k ∣ rem / d := fun k hk1 hk2 hk => h8 k hk1 hk2 (dvd_trans hk hqd)
  have hdp : Nat.Prime d := by
    rw [Nat.prime_def_lt]
    refine ⟨h4, fun m hm hmd => ?_⟩
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · simp at hmd; omega
      · rfl
    · exact absurd (dvd_trans hmd hdv) (h8 m h hm)
  refine ⟨?_, ?_, ?_, h4, ?_, ?_, ?_, hnq, ?_⟩
  · rw [List.prod_append, List.prod_singleton, mul_assoc, Nat.mul_div_cancel' hdv]; exact h1
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact h2 p h
    · simp at h; subst h; exact hdp
  · intro i hi
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hi
    rw [Refine.getElem_bang_append_lt fs [d] i hi]
    by_cases hi1 : i + 1 < fs.length
    · rw [Refine.getElem_bang_append_lt fs [d] (i + 1) hi1]; exact h3 i (by omega)
    · have : i + 1 = fs.length := by omega
      rw [this, Refine.getElem_bang_append_length]
      exact h5 _ (Refine.getElem_bang_mem fs i hi)
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact h5 p h
    · simp at h; omega
  · intro _ p hp
    rcases List.mem_append.mp hp with h | h
    · exact le_trans (h5 p h) hq
    · simp at h; omega
  · by_cases hpr : Nat.Prime (rem / d)
    · exact Or.inr (Or.inl hpr)
    · right; right
      have hpos : 0 < rem / d := by omega
      have hm := Nat.minFac_sq_le_self hpos hpr
      have hmp : (rem / d).minFac ≥ d := by
        by_contra hlt
        have h2le : 2 ≤ (rem / d).minFac := (Nat.minFac_prime (by omega)).two_le
        exact hnq _ h2le (by omega) (Nat.minFac_dvd _)
      nlinarith
  · have : rem / d < rem := Nat.div_lt_self (by nlinarith) (by omega)
    omega

/-- the square root of `A ≥ 0` rounded to hundredths, written as GPT-5.4 did for he_071: `m = isqrt ⌊10000 A⌋`, then
`m / 100` if `A ≤ (m / 100 + 1/200)²`, else `(m + 1) / 100` -/
theorem round_sqrt_hundredths_if (A : ℚ) (hA : 0 ≤ A) (r : ℚ)
    (hr : r = (let n := ⌊A * 10000⌋₊; let m := Nat.sqrt n;
      if A ≤ ((((m : ℚ)) / 100) + (1 / 200)) ^ 2 then ((m : ℚ)) / 100 else ((m + 1 : ℚ)) / 100)) :
    r ≥ 0 ∧ (r * 100).den = 1 ∧ (r < 1 / 200 ∨ (r - 1 / 200) ^ 2 ≤ A) ∧ A ≤ (r + 1 / 200) ^ 2 := by
  simp only at hr
  set N := ⌊A * 10000⌋₊ with hN
  set m := Nat.sqrt N with hm
  have h1 : (m : ℚ) ^ 2 ≤ A * 10000 := by
    have hsq : m * m ≤ N := Nat.sqrt_le N
    have hfl : (N : ℚ) ≤ A * 10000 := Nat.floor_le (by positivity)
    have : ((m * m : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hsq
    push_cast at this
    nlinarith
  have h2 : A * 10000 < ((m : ℚ) + 1) ^ 2 := by
    have hsq : N < (m + 1) * (m + 1) := Nat.lt_succ_sqrt N
    have hfl : A * 10000 < (N : ℚ) + 1 := Nat.lt_floor_add_one _
    have : ((N + 1 : ℕ) : ℚ) ≤ (((m + 1) * (m + 1) : ℕ) : ℚ) := by exact_mod_cast hsq
    push_cast at this
    nlinarith
  have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  split_ifs at hr with hc
  · subst hr
    refine ⟨by positivity, ?_, ?_, hc⟩
    · rw [div_mul_cancel₀ _ (by norm_num : (100 : ℚ) ≠ 0)]; exact Rat.den_natCast m
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · left; rw [h0]; norm_num
      · right
        have : (1 : ℚ) ≤ m := by exact_mod_cast h0
        nlinarith
  · subst hr
    push_neg at hc
    refine ⟨by positivity, ?_, Or.inr (by nlinarith), by nlinarith⟩
    rw [div_mul_cancel₀ _ (by norm_num : (100 : ℚ) ≠ 0)]
    exact_mod_cast Rat.den_natCast (m + 1)

/-- `round_sqrt_hundredths` with the product written the other way, `⌊A * 40000⌋₊` -/
theorem round_sqrt_hundredths_r (A : ℚ) (hA : 0 ≤ A) :
    ((((Nat.sqrt ⌊A * 40000⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) ≥ 0 ∧
    (((((Nat.sqrt ⌊A * 40000⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) * 100).den = 1 ∧
    (((((Nat.sqrt ⌊A * 40000⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) < 1 / 200 ∨
      (((((Nat.sqrt ⌊A * 40000⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) - 1 / 200) ^ 2 ≤ A) ∧
    A ≤ (((((Nat.sqrt ⌊A * 40000⌋₊ + 1) / 2 : ℕ) : ℚ) / 100) + 1 / 200) ^ 2 := by
  rw [mul_comm A 40000]; exact round_sqrt_hundredths A hA

/-- `round_sqrt_hundredths_if` with the product written the other way, `⌊10000 * A⌋₊` -/
theorem round_sqrt_hundredths_if_l (A : ℚ) (hA : 0 ≤ A) (r : ℚ)
    (hr : r = (let n := ⌊10000 * A⌋₊; let m := Nat.sqrt n;
      if A ≤ ((((m : ℚ)) / 100) + (1 / 200)) ^ 2 then ((m : ℚ)) / 100 else ((m + 1 : ℚ)) / 100)) :
    r ≥ 0 ∧ (r * 100).den = 1 ∧ (r < 1 / 200 ∨ (r - 1 / 200) ^ 2 ≤ A) ∧ A ≤ (r + 1 / 200) ^ 2 :=
  round_sqrt_hundredths_if A hA r (by rw [hr, mul_comm (10000 : ℚ) A])

/-- the other trial-division step, when `¬ d ∣ rem` (he_025): `(d + 1, rem, fs)` keeps the invariant; a remainder that is
neither 1 nor prime has all its prime factors above `d`, so it is at least `(d + 1) * (d + 1)` -/
theorem trial_div_skip (d rem : ℕ) (fs : List ℕ)
    (h4 : d ≥ 2) (h5 : ∀ p ∈ fs, p ≤ d) (h8 : ∀ k, 2 ≤ k → k < d → ¬ k ∣ rem) (hg : d * d ≤ rem) (hnd : ¬ d ∣ rem) :
    (d + 1 ≥ 2) ∧ (∀ p ∈ fs, p ≤ d + 1) ∧ (rem = 1 ∨ Nat.Prime rem ∨ (d + 1) * (d + 1) ≤ rem) ∧
    (∀ k, 2 ≤ k → k < d + 1 → ¬ k ∣ rem) ∧ (rem - (d + 1) < rem - d) := by
  have hnk : ∀ k, 2 ≤ k → k < d + 1 → ¬ k ∣ rem := by
    intro k hk1 hk2 hk
    rcases Nat.lt_or_ge k d with h | h
    · exact h8 k hk1 h hk
    · have : k = d := by omega
      exact hnd (this ▸ hk)
  have hdr : d < rem := by nlinarith
  refine ⟨by omega, fun p hp => by have := h5 p hp; omega, ?_, hnk, by omega⟩
  by_cases hpr : Nat.Prime rem
  · exact Or.inr (Or.inl hpr)
  · right; right
    have hpos : 0 < rem := by nlinarith
    have hm := Nat.minFac_sq_le_self hpos hpr
    have hmp : rem.minFac ≥ d + 1 := by
      by_contra hlt
      have h2le : 2 ≤ rem.minFac := (Nat.minFac_prime (by nlinarith)).two_le
      exact hnk _ h2le (by omega) (Nat.minFac_dvd _)
    nlinarith

-- (not in `NAMES`: the trial-division and balanced-groups facts below have general conclusions such as `1 ≤ m`;
-- listed, every `lib_apply`/`lib_chain` search would try them. The engine's shape tactics name them)
/-- trial division, the loop's exit and its facts (he_025, GPT-5.4's three designs, 2026-12-21): `m` with no divisor
in `[2, d)` and `m < d * d` is 1 or prime; with `m ≥ 2` it is at least `d`; a prime at least every factor so far
extends the sorted prime factorisation -/
theorem prod_mul_pos (fs : List ℕ) (m n : ℕ) (h : fs.prod * m = n) (hn : 1 ≤ n) : 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp at h; omega
  · exact h0

theorem trial_no_div_ge (d m : ℕ) (hm : 2 ≤ m) (h8 : ∀ k, 2 ≤ k → k < d → ¬ k ∣ m) : d ≤ m := by
  by_contra h
  exact h8 m hm (by omega) dvd_rfl

theorem trial_no_div_prime (d m : ℕ) (hm : 1 ≤ m) (h8 : ∀ k, 2 ≤ k → k < d → ¬ k ∣ m) (hg : m < d * d) :
    m = 1 ∨ Nat.Prime m := by
  by_cases h1 : m = 1
  · exact Or.inl h1
  · right
    by_contra hp
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have h2le : 2 ≤ m.minFac := (Nat.minFac_prime h1).two_le
    have hlt : m.minFac < d := by
      by_contra hge
      push_neg at hge
      have := Nat.mul_le_mul hge hge
      rw [sq] at hsq
      omega
    exact h8 _ h2le hlt (Nat.minFac_dvd _)

theorem factor_append (n m : ℕ) (fs : List ℕ) (h1 : fs.prod * m = n) (h2 : ∀ p ∈ fs, Nat.Prime p)
    (h3 : ∀ i, i < fs.length - 1 → fs[i]! ≤ fs[i + 1]!) (hp : Nat.Prime m) (hle : ∀ p ∈ fs, p ≤ m) :
    (fs ++ [m]).prod = n ∧ (∀ p ∈ fs ++ [m], Nat.Prime p) ∧
    (∀ i, i < (fs ++ [m]).length - 1 → (fs ++ [m])[i]! ≤ (fs ++ [m])[i + 1]!) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.prod_append, List.prod_singleton]; exact h1
  · intro p hp'
    rcases List.mem_append.mp hp' with h | h
    · exact h2 p h
    · simp at h; subst h; exact hp
  · intro i hi
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hi
    rw [Refine.getElem_bang_append_lt fs [m] i hi]
    by_cases hi1 : i + 1 < fs.length
    · rw [Refine.getElem_bang_append_lt fs [m] (i + 1) hi1]; exact h3 i (by omega)
    · have : i + 1 = fs.length := by omega
      rw [this, Refine.getElem_bang_append_length]
      exact hle _ (Refine.getElem_bang_mem fs i hi)

theorem trial_div_aux (d m : ℕ) (h4 : d ≥ 2) (hg : d * d ≤ m) : m / d < m ∧ d ≤ m / d ∧ d ≤ m := by
  have hq : d ≤ m / d := (Nat.le_div_iff_mul_le (by omega)).mpr hg
  exact ⟨Nat.div_lt_self (by nlinarith) (by omega), hq, by nlinarith⟩

-- (not in `NAMES`: the trial-division and balanced-groups facts below have general conclusions such as `1 ≤ m`;
-- listed, every `lib_apply`/`lib_chain` search would try them. The engine's shape tactics name them)
/-- balanced by the opening `o` and closing `c`: no prefix closes more than it opens, and the counts agree -/
@[reducible] def balancedBy {α : Type} [DecidableEq α] (o c : α) (l : List α) : Prop :=
  (∀ k, k ≤ l.length → (l.take k).count c ≤ (l.take k).count o) ∧ l.count o = l.count c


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


-- Legacy `String.splitOn` with the separator " " (issue #10: he_015, he_019, he_086): Lean and Mathlib have no lemma
-- about it. `splitOn_space` reads it as `List.splitOnP (· == ' ')` on the characters (after Batteries' `splitAux_of_valid`);
-- the rest are the join/split round trips, the no-space and nonempty facts, and mergeSort by a key
-- (he_025, GPT-5.4, 2026-12-22: `Nat.factors(n)`, the old name)
/-- Mathlib's prime factorisation (`Nat.primeFactorsList`, formerly `Nat.factors`) meets the usual "factorise"
specification: its product is `n`, its elements are prime, and it is in increasing order (adjacent elements) -/
theorem primeFactorsList_spec (n : ℕ) (hn : n ≥ 1) :
    (Nat.primeFactorsList n).prod = n ∧ (∀ p ∈ Nat.primeFactorsList n, Nat.Prime p) ∧
    ∀ i, i < (Nat.primeFactorsList n).length - 1 →
      (Nat.primeFactorsList n)[i]! ≤ (Nat.primeFactorsList n)[i + 1]! := by
  refine ⟨Nat.prod_primeFactorsList (by omega), fun p hp => Nat.prime_of_mem_primeFactorsList hp, ?_⟩
  intro i hi
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  generalize Nat.primeFactorsList n = L at hs hi ⊢
  rw [getElem!_pos L i (by omega), getElem!_pos L (i + 1) (by omega)]
  exact List.pairwise_iff_getElem.mp hs i (i + 1) (by omega) (by omega) (by omega)

section SplitOnSpace
open String


theorem space_get : Pos.Raw.get " " 0 = ' ' := by decide

theorem space_next : Pos.Raw.next " " 0 = ⟨1⟩ := by decide

theorem splitOnAux_space_of_valid (l m r : List Char) (acc : List String) :
    String.splitOnAux (String.ofList (l ++ m ++ r)) " " ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ 0 acc =
      acc.reverse ++ (List.splitOnPPrepend (· == ' ') r m.reverse).map String.ofList := by
  unfold String.splitOnAux
  simp only [List.append_assoc, atEnd_iff, rawEndPos_ofList, utf8Len_append, Pos.Raw.mk_le_mk,
    Nat.add_le_add_iff_left, (by omega : utf8Len m + utf8Len r ≤ utf8Len m ↔ utf8Len r = 0),
    utf8Len_eq_zero, List.reverse_cons]
  split
  · subst r
    simpa using extract_of_valid l m []
  · obtain ⟨c, r, rfl⟩ := r.exists_cons_of_ne_nil ‹_›
    have hg : Pos.Raw.get (String.ofList (l ++ (m ++ c :: r))) ⟨utf8Len l + utf8Len m⟩ = c := by
      simpa [-ofList_append] using get_of_valid (l ++ m) (c :: r)
    have hn : Pos.Raw.next (String.ofList (l ++ (m ++ c :: r))) ⟨utf8Len l + utf8Len m⟩ =
        ⟨utf8Len l + utf8Len m + c.utf8Size⟩ := by
      simpa [-ofList_append] using next_of_valid (l ++ m) c r
    rw [hg, space_get, space_next]
    by_cases h : c = ' '
    · subst h
      have he : Pos.Raw.extract (String.ofList (l ++ (m ++ ' ' :: r))) ⟨utf8Len l⟩
          ⟨utf8Len l + utf8Len m⟩ = String.ofList m := by
        simpa [-ofList_append] using extract_of_valid l m (' ' :: r)
      have h1 : Char.utf8Size ' ' = 1 := by decide
      simp only [beq_self_eq_true, ↓reduceIte, hn]
      rw [if_pos (by decide)]
      have hu : (⟨utf8Len l + utf8Len m + Char.utf8Size ' '⟩ : Pos.Raw).unoffsetBy ⟨1⟩ =
          ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy, Pos.Raw.ext_iff, h1]
      rw [hu, he]
      have := splitOnAux_space_of_valid (l ++ m ++ [' ']) [] r (String.ofList m :: acc)
      simp only [utf8Len_append, utf8Len_nil, Nat.add_zero, List.append_assoc, List.cons_append,
        List.nil_append, utf8Len_cons] at this
      simp only [Nat.add_assoc, Nat.zero_add] at this ⊢
      rw [this]
      simp [List.splitOnPPrepend_cons_eq_ite]
    · have hb : (c == ' ') = false := by simpa using h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Pos.Raw.unoffsetBy_zero, hn]
      have := splitOnAux_space_of_valid l (m ++ [c]) r acc
      simp only [utf8Len_append, utf8Len_cons, utf8Len_nil, List.append_assoc, List.cons_append,
        List.nil_append, Nat.zero_add] at this
      simp only [Nat.add_assoc] at this ⊢
      rw [this]
      simp [List.splitOnPPrepend_cons_eq_ite, h]
termination_by r.length

theorem splitOn_space (s : String) :
    s.splitOn " " = (List.splitOnP (· == ' ') s.toList).map String.ofList := by
  have := splitOnAux_space_of_valid [] [] s.toList []
  simp only [List.append_nil, List.nil_append, String.ofList_toList, utf8Len_nil, Nat.add_zero,
    List.reverse_nil] at this
  unfold String.splitOn
  rw [if_neg (by decide)]
  exact this.trans (by simp)

theorem splitOn_space' (s : String) :
    s.splitOn " " = (s.toList.splitOn ' ').map String.ofList := by
  rw [splitOn_space, List.splitOn_eq_splitOnP]

theorem splitOnPPrepend_no_sep {α : Type} (p : α → Bool) : ∀ (xs acc : List α),
    (∀ x ∈ acc, p x = false) → ∀ l ∈ List.splitOnPPrepend p xs acc, ∀ x ∈ l, p x = false
  | [], acc, h => by
      intro l hl x hx
      simp only [List.splitOnPPrepend_nil, List.mem_singleton] at hl
      subst hl; exact h x (List.mem_reverse.mp hx)
  | a :: t, acc, h => by
      rw [List.splitOnPPrepend_cons_eq_ite]
      split
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · intro x hx; exact h x (List.mem_reverse.mp hx)
        · exact splitOnPPrepend_no_sep p t [] (by simp) l hl
      · refine splitOnPPrepend_no_sep p t (a :: acc) ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa using ‹¬p x = true›
        · exact h x hx

theorem space_toList : (" " : String).toList = [' '] := by decide

theorem splitOn_space_no_space (s : String) : ∀ w ∈ s.splitOn " ", ' ' ∉ w.toList := by
  intro w hw
  rw [splitOn_space] at hw
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
  rw [String.toList_ofList]
  intro hm
  have := splitOnPPrepend_no_sep (· == ' ') s.toList [] (by simp) l hl ' ' hm
  simp at this

theorem splitOn_space_ne_nil (s : String) : s.splitOn " " ≠ [] := by
  rw [splitOn_space]; simp [List.splitOnP_ne_nil]

theorem splitOn_intercalate_space (ws : List String) (h : ∀ w ∈ ws, ' ' ∉ w.toList) (hne : ws ≠ []) :
    (" ".intercalate ws).splitOn " " = ws := by
  rw [splitOn_space', String.toList_intercalate, space_toList, List.splitOn_intercalate]
  · simp
  · simpa using h
  · simpa using hne

theorem intercalate_splitOn_space (s : String) : " ".intercalate (s.splitOn " ") = s := by
  apply String.toList_injective
  rw [String.toList_intercalate, splitOn_space', space_toList]
  simpa [Function.comp_def] using List.intercalate_splitOn (xs := s.toList) ' '


theorem space_not_mem_toString (n : Nat) : ' ' ∉ (toString n).toList := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  intro h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  revert this; decide

theorem splitOn_intercalate_guard (L : List String) (hne : ∀ w ∈ L, w ≠ "") (hns : ∀ w ∈ L, ' ' ∉ w.toList) :
    (if " ".intercalate L = "" then [] else (" ".intercalate L).splitOn " ") = L := by
  by_cases hL : L = []
  · subst hL; simp [String.intercalate_nil]
  · have hsp := splitOn_intercalate_space L hns hL
    split
    · rename_i hr
      rw [hr, splitOn_space] at hsp
      have h0 : "" ∈ L := by rw [← hsp]; simp
      exact absurd rfl (hne "" h0)
    · exact hsp.symm ▸ rfl

theorem mergeSort_key_adj {α : Type} [Inhabited α] (l : List α) (key : α → Nat) :
    ∀ j, j < (l.mergeSort (fun a b => decide (key a ≤ key b))).length - 1 →
      key (l.mergeSort (fun a b => decide (key a ≤ key b)))[j]! ≤
        key (l.mergeSort (fun a b => decide (key a ≤ key b)))[j + 1]! := by
  intro j hj
  generalize hL : l.mergeSort (fun a b => decide (key a ≤ key b)) = L at hj ⊢
  have hs : L.Pairwise (fun a b => decide (key a ≤ key b)) := by
    rw [← hL]
    exact List.pairwise_mergeSort (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) _
  have hl := (List.pairwise_iff_getElem.mp hs) j (j + 1) (by omega) (by omega) (by omega)
  simp only [decide_eq_true_eq] at hl
  rw [getElem!_pos L j (by omega), getElem!_pos L (j + 1) (by omega)]
  exact hl

theorem getElem_bang_map_of_lt {α β : Type} [Inhabited α] [Inhabited β] (l : List α) (f : α → β) (i : Nat)
    (h : i < l.length) : (l.map f)[i]! = f l[i]! := by
  rw [getElem!_pos (l.map f) i (by simpa using h), getElem!_pos l i h, List.getElem_map]

theorem nospace_mergeSort_guard (s : String) (le : String → String → Bool) :
    ∀ w ∈ (if s = "" then [] else s.splitOn " ").mergeSort le, ' ' ∉ w.toList := by
  intro w hw
  rw [List.mem_mergeSort] at hw
  split at hw
  · simp at hw
  · exact splitOn_space_no_space s w hw

theorem nonempty_words_guard (s : String) (le : String → String → Bool) (names : List String)
    (h : s = "" ∨ ∀ t ∈ s.splitOn " ", t ∈ names) (hn : "" ∉ names) :
    ∀ w ∈ (if s = "" then [] else s.splitOn " ").mergeSort le, w ≠ "" := by
  intro w hw
  rw [List.mem_mergeSort] at hw
  split at hw
  · simp at hw
  · rcases h with h | h
    · contradiction
    · intro he; subst he; exact hn (h _ hw)
end SplitOnSpace

-- Efficient algorithms for the problems Verina states as "the best over every subsequence" (2^n), each proved
-- correct by induction (2026-12-24, Prof. Hou's direction: specifications toward the efficient method). The
-- programs are polynomial: LIS n², LCS n·m, maximum product n. `mem_allsub_iff` ties Verina's enumeration to
-- `List.Sublist`, so each task's own postcondition stays the judge.

/-! Subsequences as Verina writes them: `(xs.foldl fun acc x => acc ++ acc.map (fun sub => x :: sub)) [[]] |>.map List.reverse`
lists exactly the sublists of `xs`. -/

theorem mem_foldl_allsub_gen {α : Type} (xs : List α) : ∀ (acc : List (List α)) (m : List α),
    m ∈ xs.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) acc ↔ ∃ a ∈ acc, ∃ s : List α, s.Sublist xs ∧ m = s.reverse ++ a := by
  induction xs with
  | nil => intro acc m; simp
  | cons x xs ih =>
    intro acc m
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨a, ha, s, hs, rfl⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact ⟨a, ha, s, hs.cons x, rfl⟩
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        exact ⟨a', ha', x :: s, hs.cons_cons x, by simp⟩
    · rintro ⟨a, ha, s, hs, rfl⟩
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
      · exact ⟨a, List.mem_append_left _ ha, s, hs, rfl⟩
      · exact ⟨x :: a, List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩), r, hr, by simp⟩

theorem mem_allsub_iff {α : Type} (xs l : List α) :
    l ∈ (xs.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) [[]]).map List.reverse ↔ l.Sublist xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨a, ha, s, hs, rfl⟩ := (mem_foldl_allsub_gen xs [[]] m).mp hm
    simp at ha; subst ha; simpa using hs
  · intro h
    exact ⟨l.reverse, (mem_foldl_allsub_gen xs [[]] _).mpr ⟨[], by simp, l, h, by simp⟩, by simp⟩

theorem mem_allsub_arr_iff {α : Type} (xs : Array α) (l : List α) :
    l ∈ (xs.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) [[]]).map List.reverse ↔ l.Sublist xs.toList := by
  rw [← Array.foldl_toList]; exact mem_allsub_iff xs.toList l


/-- the form `simp` leaves after `List.mem_map` -/
theorem exists_mem_allsub_iff {α : Type} (xs l : List α) :
    (∃ m, m ∈ xs.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) [[]] ∧ m.reverse = l) ↔ l.Sublist xs := by
  rw [← mem_allsub_iff, List.mem_map]

theorem exists_mem_allsub_arr_iff {α : Type} (xs : Array α) (l : List α) :
    (∃ m, m ∈ xs.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) [[]] ∧ m.reverse = l) ↔ l.Sublist xs.toList := by
  rw [← mem_allsub_arr_iff, List.mem_map]

/-! The maximum of a list of naturals folded from 0. -/

theorem fmax0_ge_gen (L : List Nat) : ∀ (m : Nat), m ≤ L.foldl max m ∧ ∀ y ∈ L, y ≤ L.foldl max m := by
  induction L with
  | nil => intro m; simp
  | cons x L ih =>
    intro m
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max m x)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans (le_max_right _ _) h1
    · exact h2 y hy

theorem fmax0_ge (L : List Nat) (y : Nat) (h : y ∈ L) : y ≤ L.foldl max 0 := (fmax0_ge_gen L 0).2 y h

theorem fmax0_mem_gen (L : List Nat) : ∀ (m : Nat), L.foldl max m = m ∨ L.foldl max m ∈ L := by
  induction L with
  | nil => intro m; simp
  | cons x L ih =>
    intro m
    simp only [List.foldl_cons]
    rcases ih (max m x) with h | h
    · rw [h]; rcases max_choice m x with e | e <;> rw [e] <;> simp
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem fmax0_mem (L : List Nat) : L.foldl max 0 = 0 ∨ L.foldl max 0 ∈ L := fmax0_mem_gen L 0

/-! Longest strictly increasing subsequence, by dynamic programming: `lisTab xs` pairs each element of `xs` with the
length of the longest increasing sublist of `xs` that starts at it (n² time). -/

def lisTab : List Int → List (Int × Nat)
  | [] => []
  | x :: xs =>
    let t := lisTab xs
    (x, 1 + ((t.filter (fun p => decide (x < p.1))).map Prod.snd).foldl max 0) :: t

/-- The length of the longest strictly increasing subsequence (n² time). -/
def lisLength (xs : List Int) : Nat := ((lisTab xs).map Prod.snd).foldl max 0

theorem lisTab_sound (xs : List Int) : ∀ p ∈ lisTab xs,
    ∃ l : List Int, (p.1 :: l).Sublist xs ∧ (p.1 :: l).Pairwise (· < ·) ∧ p.2 = l.length + 1 := by
  induction xs with
  | nil => simp [lisTab]
  | cons x xs ih =>
    intro p hp
    simp only [lisTab, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rcases fmax0_mem (((lisTab xs).filter (fun p => decide (x < p.1))).map Prod.snd) with h0 | hm
      · refine ⟨[], (List.nil_sublist xs).cons_cons x, by simp, ?_⟩
        simp only [h0]; simp
      · obtain ⟨q, hq, hq2⟩ := List.mem_map.mp hm
        rw [List.mem_filter] at hq
        obtain ⟨hq, hxq⟩ := hq
        simp only [decide_eq_true_eq] at hxq
        obtain ⟨l, hsub, hpw, hlen⟩ := ih q hq
        refine ⟨q.1 :: l, hsub.cons_cons x, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, hpw⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hxq
          · exact lt_trans hxq ((List.pairwise_cons.mp hpw).1 z hz)
        · simp only [← hq2, hlen, List.length_cons]; omega
    · obtain ⟨l, hsub, hpw, hlen⟩ := ih p hp
      exact ⟨l, hsub.cons x, hpw, hlen⟩

theorem lisTab_complete (xs : List Int) : ∀ (y : Int) (l : List Int), (y :: l).Sublist xs → (y :: l).Pairwise (· < ·) →
    ∃ p ∈ lisTab xs, p.1 = y ∧ l.length + 1 ≤ p.2 := by
  induction xs with
  | nil => intro y l h; simp at h
  | cons x xs ih =>
    intro y l hsub hpw
    rcases List.sublist_cons_iff.mp hsub with hs | ⟨r, hr, hs⟩
    · obtain ⟨p, hp, h1, h2⟩ := ih y l hs hpw
      exact ⟨p, by simp only [lisTab, List.mem_cons]; exact Or.inr hp, h1, h2⟩
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨_, by simp only [lisTab]; exact List.mem_cons_self .., rfl, ?_⟩
      cases l with
      | nil => simp
      | cons z r' =>
        have hxz : y < z := (List.pairwise_cons.mp hpw).1 z (by simp)
        obtain ⟨q, hq, hq1, hq2⟩ := ih z r' hs (List.pairwise_cons.mp hpw).2
        have hin : q.2 ∈ ((lisTab xs).filter (fun p => decide (y < p.1))).map Prod.snd :=
          List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hq1, hxz]⟩, rfl⟩
        have := fmax0_ge _ _ hin
        simp only [List.length_cons] at hq2 ⊢
        omega

theorem lisLength_spec (xs : List Int) :
    (∃ l : List Int, l.Sublist xs ∧ l.Pairwise (· < ·) ∧ l.length = lisLength xs) ∧
    ∀ l : List Int, l.Sublist xs → l.Pairwise (· < ·) → l.length ≤ lisLength xs := by
  constructor
  · rcases fmax0_mem ((lisTab xs).map Prod.snd) with h0 | hm
    · exact ⟨[], List.nil_sublist _, List.Pairwise.nil, by simp [lisLength, h0]⟩
    · obtain ⟨p, hp, hp2⟩ := List.mem_map.mp hm
      obtain ⟨l, hsub, hpw, hlen⟩ := lisTab_sound xs p hp
      exact ⟨p.1 :: l, hsub, hpw, by simp [lisLength, ← hp2, hlen]⟩
  · intro l hsub hpw
    cases l with
    | nil => simp
    | cons y l =>
      obtain ⟨p, hp, _, h2⟩ := lisTab_complete xs y l hsub hpw
      have := fmax0_ge ((lisTab xs).map Prod.snd) p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [List.length_cons, lisLength]; omega

/-! Longest common subsequence, by dynamic programming over the suffixes of `b` (n·m steps). -/

/-- the lcsLonger of two lists, the first on a tie -/
def lcsLonger {α : Type} (u v : List α) : List α := if v.length ≤ u.length then u else v

/-- one column of the table: from `prev = [LCS xs s | s ∈ b.tails]`, the column `[LCS (x :: xs) s | s ∈ b.tails]` -/
def lcsCol {α : Type} [DecidableEq α] (x : α) : List α → List (List α) → List (List α)
  | [], _ => [[]]
  | y :: ys, prev =>
    let rest := lcsCol x ys prev.tail
    (if x = y then x :: prev.tail.headD [] else lcsLonger (prev.headD []) (rest.headD [])) :: rest

def lcsTab {α : Type} [DecidableEq α] (b : List α) : List α → List (List α)
  | [] => List.replicate (b.length + 1) []
  | x :: xs => lcsCol x b (lcsTab b xs)

/-- A longest common subsequence of `a` and `b` (n·m steps). -/
def lcs {α : Type} [DecidableEq α] (a b : List α) : List α := (lcsTab b a).headD []

def IsLCS {α : Type} (a b c : List α) : Prop :=
  c.Sublist a ∧ c.Sublist b ∧ ∀ l : List α, l.Sublist a → l.Sublist b → l.length ≤ c.length

theorem sublist_tail_of_cons {α : Type} {l xs : List α} {x : α} (h : l.Sublist (x :: xs)) : l.tail.Sublist xs := by
  rcases List.sublist_cons_iff.mp h with h | ⟨r, rfl, hr⟩
  · exact (List.tail_sublist l).trans h
  · simpa using hr

theorem forall2_headD {α β : Type} (R : β → α → Prop) (d : β) : ∀ (l : List β) (s : α) (t : List α),
    List.Forall₂ R l (s :: t) → R (l.headD d) s := by
  intro l s t h
  cases h with
  | cons h1 _ => simpa using h1

theorem tails_cons_head {α : Type} (ys : List α) : ∃ t, ys.tails = ys :: t := by
  cases ys <;> simp [List.tails]

theorem lcsCol_spec {α : Type} [DecidableEq α] (x : α) (xs : List α) : ∀ (ys : List α) (prev : List (List α)),
    List.Forall₂ (fun c s => IsLCS xs s c) prev ys.tails →
    List.Forall₂ (fun c s => IsLCS (x :: xs) s c) (lcsCol x ys prev) ys.tails := by
  intro ys
  induction ys with
  | nil =>
    intro prev _
    simp only [lcsCol, List.tails]
    refine List.Forall₂.cons ⟨List.nil_sublist _, List.nil_sublist _, ?_⟩ List.Forall₂.nil
    intro l _ hl; have := List.sublist_nil.mp hl; subst this; simp
  | cons y ys ih =>
    intro prev hprev
    simp only [List.tails] at hprev
    rcases hprev with _ | ⟨hp0, hrest⟩
    rename_i p0 prest
    simp only [lcsCol, List.tails, List.tail_cons, List.headD_cons]
    have hR := ih prest hrest
    -- heads: the column for `ys` starts with LCS(xs, ys) and LCS(x :: xs, ys)
    obtain ⟨tt, htt⟩ := tails_cons_head ys
    have hP := forall2_headD (fun c s => IsLCS xs s c) [] prest ys tt (htt ▸ hrest)
    have hQ := forall2_headD (fun c s => IsLCS (x :: xs) s c) [] _ ys tt (htt ▸ hR)
    refine List.Forall₂.cons ?_ hR
    split_ifs with hxy
    · subst hxy
      obtain ⟨h1, h2, h3⟩ := hP
      refine ⟨h1.cons_cons x, h2.cons_cons x, ?_⟩
      intro l hla hlb
      cases l with
      | nil => simp
      | cons z l' =>
        have := h3 l' (by simpa using sublist_tail_of_cons hla) (by simpa using sublist_tail_of_cons hlb)
        simp only [List.length_cons]; omega
    · obtain ⟨a1, a2, a3⟩ := hp0
      obtain ⟨b1, b2, b3⟩ := hQ
      have hle : ∀ l : List α, l.Sublist (x :: xs) → l.Sublist (y :: ys) → l.length ≤ p0.length ∨ l.length ≤ ((lcsCol x ys prest).headD []).length := by
        intro l hla hlb
        cases l with
        | nil => simp
        | cons z l' =>
          by_cases hzx : z = x
          · subst hzx
            right
            rcases List.sublist_cons_iff.mp hlb with h | ⟨r, hr, _⟩
            · exact b3 _ hla h
            · simp only [List.cons.injEq] at hr; exact absurd hr.1 hxy
          · left
            rcases List.sublist_cons_iff.mp hla with h | ⟨r, hr, _⟩
            · exact a3 _ h hlb
            · simp only [List.cons.injEq] at hr; exact absurd hr.1 hzx
      unfold lcsLonger
      split_ifs with hl
      · refine ⟨a1.cons x, a2, ?_⟩
        intro l hla hlb; rcases hle l hla hlb with h | h <;> omega
      · refine ⟨b1, b2.cons y, ?_⟩
        intro l hla hlb; rcases hle l hla hlb with h | h <;> omega

theorem lcsTab_spec {α : Type} [DecidableEq α] (b : List α) : ∀ (a : List α),
    List.Forall₂ (fun c s => IsLCS a s c) (lcsTab b a) b.tails := by
  intro a
  induction a with
  | nil =>
    simp only [lcsTab]
    induction b with
    | nil => simp [IsLCS, List.tails]
    | cons y ys ih =>
      simp only [List.length_cons, List.replicate_succ, List.tails]
      refine List.Forall₂.cons ⟨List.nil_sublist _, List.nil_sublist _, ?_⟩ ih
      intro l hl _; have := List.sublist_nil.mp hl; subst this; simp
  | cons x xs ih => exact lcsCol_spec x xs b _ ih

theorem lcs_spec {α : Type} [DecidableEq α] (a b : List α) :
    (lcs a b).Sublist a ∧ (lcs a b).Sublist b ∧ ∀ l : List α, l.Sublist a → l.Sublist b → l.length ≤ (lcs a b).length := by
  have h := lcsTab_spec b a
  obtain ⟨tt, htt⟩ := tails_cons_head b
  rw [htt] at h
  exact forall2_headD (fun c s => IsLCS a s c) [] _ b tt h

/-! Maximum product of a nonempty subsequence: the largest and the smallest product, carried along the list (n steps). -/

def maxMinProd : List Int → Int × Int
  | [] => (1, 1)
  | [x] => (x, x)
  | x :: y :: rest =>
    let p := maxMinProd (y :: rest)
    (max (max p.1 x) (max (x * p.1) (x * p.2)), min (min p.2 x) (min (x * p.1) (x * p.2)))

/-- The largest product of a nonempty subsequence (n steps). -/
def maxProduct (xs : List Int) : Int := (maxMinProd xs).1

theorem foldl_mul_eq (l : List Int) : ∀ (a : Int), l.foldl (· * ·) a = a * l.prod := by
  induction l with
  | nil => intro a; simp
  | cons x l ih => intro a; simp only [List.foldl_cons, List.prod_cons, ih]; ring

theorem maxMinProd_spec (xs : List Int) : ∀ (x : Int),
    (∃ s : List Int, s.Sublist (x :: xs) ∧ s ≠ [] ∧ s.prod = (maxMinProd (x :: xs)).1) ∧
    (∃ s : List Int, s.Sublist (x :: xs) ∧ s ≠ [] ∧ s.prod = (maxMinProd (x :: xs)).2) ∧
    ∀ s : List Int, s.Sublist (x :: xs) → s ≠ [] → (maxMinProd (x :: xs)).2 ≤ s.prod ∧ s.prod ≤ (maxMinProd (x :: xs)).1 := by
  induction xs with
  | nil =>
    intro x
    refine ⟨⟨[x], List.Sublist.refl _, by simp, by simp [maxMinProd]⟩, ⟨[x], List.Sublist.refl _, by simp, by simp [maxMinProd]⟩, ?_⟩
    intro s hs hne
    rcases List.sublist_cons_iff.mp hs with h | ⟨r, rfl, hr⟩
    · exact absurd (List.sublist_nil.mp h) hne
    · rw [List.sublist_nil.mp hr]; simp [maxMinProd]
  | cons y rest ih =>
    intro x
    obtain ⟨⟨sh, hsh, hshn, hshp⟩, ⟨sl, hsl, hsln, hslp⟩, hall⟩ := ih y
    simp only [maxMinProd]
    generalize maxMinProd (y :: rest) = p at hshp hslp hall
    obtain ⟨h, l⟩ := p
    simp only at hshp hslp hall ⊢
    have wit : ∀ v, v = h ∨ v = l ∨ v = x ∨ v = x * h ∨ v = x * l →
        ∃ s : List Int, s.Sublist (x :: y :: rest) ∧ s ≠ [] ∧ s.prod = v := by
      intro v hv
      rcases hv with hv | hv | hv | hv | hv <;> rw [hv]
      · exact ⟨sh, hsh.cons x, hshn, hshp⟩
      · exact ⟨sl, hsl.cons x, hsln, hslp⟩
      · exact ⟨[x], (List.nil_sublist _).cons_cons x, by simp, by simp⟩
      · exact ⟨x :: sh, hsh.cons_cons x, by simp, by simp [hshp]⟩
      · exact ⟨x :: sl, hsl.cons_cons x, by simp, by simp [hslp]⟩
    refine ⟨wit _ ?_, wit _ ?_, ?_⟩
    · rcases max_choice (max h x) (max (x * h) (x * l)) with e | e <;> rw [e]
      · rcases max_choice h x with e2 | e2 <;> rw [e2] <;> simp
      · rcases max_choice (x * h) (x * l) with e2 | e2 <;> rw [e2] <;> simp
    · rcases min_choice (min l x) (min (x * h) (x * l)) with e | e <;> rw [e]
      · rcases min_choice l x with e2 | e2 <;> rw [e2] <;> simp
      · rcases min_choice (x * h) (x * l) with e2 | e2 <;> rw [e2] <;> simp
    · intro s hs hne
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
      · obtain ⟨h1, h2⟩ := hall s hs hne
        constructor
        · exact le_trans (min_le_of_left_le (min_le_left _ _)) h1
        · exact le_trans h2 (le_max_of_le_left (le_max_left _ _))
      · by_cases hrn : r = []
        · subst hrn; simp
        · obtain ⟨h1, h2⟩ := hall r hr hrn
          simp only [List.prod_cons]
          constructor
          · apply min_le_of_right_le
            rcases le_total 0 x with hx | hx
            · exact min_le_of_right_le (by nlinarith)
            · exact min_le_of_left_le (by nlinarith)
          · apply le_max_of_le_right
            rcases le_total 0 x with hx | hx
            · exact le_max_of_le_left (by nlinarith)
            · exact le_max_of_le_right (by nlinarith)

theorem maxProduct_spec (xs : List Int) (hne : xs ≠ []) :
    (∃ s : List Int, s.Sublist xs ∧ s ≠ [] ∧ s.prod = maxProduct xs) ∧
    ∀ s : List Int, s.Sublist xs → s ≠ [] → s.prod ≤ maxProduct xs := by
  obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨h1, _, h3⟩ := maxMinProd_spec xs' x
  exact ⟨h1, fun s hs hn => (h3 s hs hn).2⟩

/-! Efficient algorithms for two HumanEval specifications that enumerate (2026-12-25): the lexicographically least
walk of `k` cells (every walk is listed by the specification: 4^k of them) by a greedy walk, and the count of the
n-digit numbers that start or end with 1 (10^n numbers listed) as a closed form. -/

/-- every walk of `k` cells: a start in `cells`, then each next cell one of `step` of the last -/
def walks {α : Type} [Inhabited α] (cells : List α) (step : α → List α) : Nat → List (List α)
  | 0 => [[]]
  | 1 => cells.map (fun c => [c])
  | k + 2 => (walks cells step (k + 1)).flatMap (fun w => (step w.getLast!).map (fun q => w ++ [q]))

def minOf (l : List Nat) : Nat := l.foldl min (l.headD 0)

theorem minOf_spec (l : List Nat) (h : l ≠ []) : minOf l ∈ l ∧ ∀ x ∈ l, minOf l ≤ x := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [minOf, List.headD_cons, List.foldl_cons, Nat.min_self]
  have key : ∀ (t : List Nat) (b : Nat), (t.foldl min b = b ∨ t.foldl min b ∈ t) ∧
      t.foldl min b ≤ b ∧ ∀ x ∈ t, t.foldl min b ≤ x := by
    intro t
    induction t with
    | nil => intro b; simp
    | cons y r ih =>
      intro b
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      obtain ⟨h1, h2, h3⟩ := ih (min b y)
      refine ⟨?_, by omega, by omega, h3⟩
      rcases h1 with h1 | h1
      · rw [h1]; rcases Nat.le_total b y with hb | hb
        · left; omega
        · right; left; omega
      · right; right; exact h1
  obtain ⟨h1, h2, h3⟩ := key t a
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · rw [h1]; simp
    · simp [h1]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h2
    · exact h3 x hx

/-- lexicographic comparison of `a ++ x` and `b ++ y` when `a`, `b` have the same length -/
theorem lt_append_iff (a b x y : List Nat) (h : a.length = b.length) :
    a ++ x < b ++ y ↔ a < b ∨ (a = b ∧ x < y) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [List.not_lt_nil]
    | cons _ _ => simp at h
  | cons p a ih =>
    cases b with
    | nil => simp at h
    | cons q b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, List.cons_lt_cons_iff, ih b h, List.cons.injEq]
      constructor
      · rintro (h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ⟨rfl, h2⟩)
        · exact Or.inr ⟨⟨rfl, rfl⟩, h3⟩
      · rintro ((h1 | ⟨rfl, h2⟩) | ⟨⟨rfl, rfl⟩, h3⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨rfl, Or.inl h2⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩

theorem lt_or_gt_of_ne_len (a b : List Nat) (h : a.length = b.length) (hne : a ≠ b) : a < b ∨ b < a := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at h
  | cons p a ih =>
    cases b with
    | nil => simp at h
    | cons q b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_lt_cons_iff]
      rcases Nat.lt_trichotomy p q with hpq | rfl | hpq
      · exact Or.inl (Or.inl hpq)
      · have : a ≠ b := fun e => hne (by rw [e])
        rcases ih b h this with h1 | h1
        · exact Or.inl (Or.inr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inr ⟨rfl, h1⟩)
      · exact Or.inr (Or.inl hpq)

theorem lt_asymm_nat (a b : List Nat) (h : a < b) : ¬ b < a := by
  induction a generalizing b with
  | nil => intro h'; exact List.not_lt_nil _ h'
  | cons p a ih =>
    cases b with
    | nil => exact absurd h (List.not_lt_nil _)
    | cons q b =>
      simp only [List.cons_lt_cons_iff] at h ⊢
      rcases h with h | ⟨rfl, h⟩
      · rintro (h' | ⟨h', _⟩) <;> omega
      · rintro (h' | ⟨_, h'⟩)
        · omega
        · exact ih b h h'

theorem walks_length {α : Type} [Inhabited α] (cells : List α) (step : α → List α) :
    ∀ k, ∀ w ∈ walks cells step k, w.length = k
  | 0 => by simp [walks]
  | 1 => by simp [walks]
  | k + 2 => by
    intro w hw
    simp only [walks, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨v, hv, q, _, rfl⟩ := hw
    simp [walks_length cells step (k + 1) v hv]

theorem walks_succ {α : Type} [Inhabited α] (cells : List α) (step : α → List α) (j : Nat) (hj : 1 ≤ j) :
    walks cells step (j + 1) = (walks cells step j).flatMap (fun w => (step w.getLast!).map (fun q => w ++ [q])) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rfl

/-- the greedy walk: `S` holds every last cell of a walk whose values are `acc` (the least so far) -/
def lexWalkGo {α : Type} [DecidableEq α] (step : α → List α) (val : α → Nat) :
    Nat → List α → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, S, acc =>
    let cand := (S.flatMap step).dedup
    let m := minOf (cand.map val)
    lexWalkGo step val k (cand.filter (fun c => val c = m)) (acc ++ [m])

/-- the lexicographically least list of values along a walk of `k` cells, in about k·|cells| steps -/
def lexMinWalk {α : Type} [DecidableEq α] (cells : List α) (step : α → List α) (val : α → Nat) (k : Nat) : List Nat :=
  if k = 0 then [] else
    let m := minOf (cells.map val)
    lexWalkGo step val (k - 1) (cells.dedup.filter (fun c => val c = m)) [m]

def WalkInv {α : Type} [Inhabited α] (cells : List α) (step : α → List α) (val : α → Nat)
    (j : Nat) (S : List α) (acc : List Nat) : Prop :=
  S ≠ [] ∧ (∀ s ∈ S, s ∈ cells ∧ ∃ w ∈ walks cells step j, w.map val = acc ∧ w.getLast! = s) ∧
    (∀ w ∈ walks cells step j, w.map val = acc → w.getLast! ∈ S) ∧
    (∀ w ∈ walks cells step j, ¬ w.map val < acc) ∧ acc.length = j

theorem walkInv_step {α : Type} [Inhabited α] [DecidableEq α] (cells : List α) (step : α → List α) (val : α → Nat)
    (hstep : ∀ c ∈ cells, step c ≠ [] ∧ ∀ q ∈ step c, q ∈ cells)
    (j : Nat) (hj : 1 ≤ j) (S : List α) (acc : List Nat) (h : WalkInv cells step val j S acc) :
    WalkInv cells step val (j + 1)
      (((S.flatMap step).dedup).filter (fun c => val c = minOf (((S.flatMap step).dedup).map val)))
      (acc ++ [minOf (((S.flatMap step).dedup).map val)]) := by
  obtain ⟨hS, hS1, hS2, hS3, hlen⟩ := h
  set cand := (S.flatMap step).dedup with hcand
  have hcne : cand ≠ [] := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hstep s (hS1 s hs).1).1
    exact List.ne_nil_of_mem (a := q) (by rw [hcand, List.mem_dedup, List.mem_flatMap]; exact ⟨s, hs, hq⟩)
  obtain ⟨hm1, hm2⟩ := minOf_spec (cand.map val) (by simpa using hcne)
  set m := minOf (cand.map val) with hm
  have hmemc : ∀ q, q ∈ cand ↔ ∃ s ∈ S, q ∈ step s := by
    intro q; rw [hcand, List.mem_dedup, List.mem_flatMap]
  unfold WalkInv
  rw [walks_succ cells step j hj]
  refine ⟨?_, ?_, ?_, ?_, by simp [hlen]⟩
  · obtain ⟨c, hc, hcv⟩ := List.mem_map.mp hm1
    exact List.ne_nil_of_mem (a := c) (List.mem_filter.mpr ⟨hc, by simp [hcv]⟩)
  · intro s' hs'
    obtain ⟨hs'c, hs'v⟩ := List.mem_filter.mp hs'
    obtain ⟨s, hs, hq⟩ := (hmemc s').mp hs'c
    obtain ⟨hsc, w, hw, hwv, hwl⟩ := hS1 s hs
    refine ⟨(hstep s hsc).2 s' hq, w ++ [s'], ?_, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨w, hw, List.mem_map.mpr ⟨s', by rw [hwl]; exact hq, rfl⟩⟩
    · simp [hwv, of_decide_eq_true hs'v]
    · simp
  · intro w' hw' hv
    obtain ⟨w, hw, q, hq, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hw'
    have hwlen := walks_length cells step j w hw
    simp only [List.map_append, List.map_cons, List.map_nil] at hv
    obtain ⟨h1, h2⟩ := List.append_inj hv (by simp [hwlen, hlen])
    have hq' : q ∈ cand := (hmemc q).mpr ⟨_, hS2 w hw h1, hq⟩
    have hl : (w ++ [q]).getLast! = q := by simp [List.getLast!_eq_getLast?_getD]
    rw [hl]
    exact List.mem_filter.mpr ⟨hq', by simp_all⟩
  · intro w' hw'
    obtain ⟨w, hw, q, hq, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hw'
    have hwlen := walks_length cells step j w hw
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [lt_append_iff _ _ _ _ (by simp [hwlen, hlen])]
    rintro (h1 | ⟨h1, h2⟩)
    · exact hS3 w hw h1
    · have hq' : q ∈ cand := (hmemc q).mpr ⟨_, hS2 w hw h1, hq⟩
      have := hm2 (val q) (List.mem_map.mpr ⟨q, hq', rfl⟩)
      simp only [List.cons_lt_cons_iff, List.not_lt_nil, and_false, or_false] at h2
      omega

theorem lexWalkGo_spec {α : Type} [Inhabited α] [DecidableEq α] (cells : List α) (step : α → List α)
    (val : α → Nat) (hstep : ∀ c ∈ cells, step c ≠ [] ∧ ∀ q ∈ step c, q ∈ cells) :
    ∀ k j S acc, 1 ≤ j → WalkInv cells step val j S acc →
      (∃ w ∈ walks cells step (j + k), w.map val = lexWalkGo step val k S acc) ∧
        ∀ w ∈ walks cells step (j + k), ¬ w.map val < lexWalkGo step val k S acc := by
  intro k
  induction k with
  | zero =>
    intro j S acc _ h
    obtain ⟨hS, hS1, _, hS3, _⟩ := h
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS
    obtain ⟨_, w, hw, hwv, _⟩ := hS1 s hs
    exact ⟨⟨w, hw, hwv⟩, hS3⟩
  | succ k ih =>
    intro j S acc hj h
    have := ih (j + 1) _ _ (by omega) (walkInv_step cells step val hstep j hj S acc h)
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact this

/-- the greedy walk is the lexicographically least walk of `k` cells -/
theorem lexMinWalk_spec {α : Type} [Inhabited α] [DecidableEq α] (cells : List α) (step : α → List α)
    (val : α → Nat) (hcells : cells ≠ []) (hstep : ∀ c ∈ cells, step c ≠ [] ∧ ∀ q ∈ step c, q ∈ cells)
    (k : Nat) (hk : 1 ≤ k) :
    (∃ w ∈ walks cells step k, w.map val = lexMinWalk cells step val k) ∧
      ∀ w ∈ walks cells step k, ¬ w.map val < lexMinWalk cells step val k := by
  obtain ⟨hm1, hm2⟩ := minOf_spec (cells.map val) (by simpa using hcells)
  set m := minOf (cells.map val) with hm
  have hinv : WalkInv cells step val 1 (cells.dedup.filter (fun c => val c = m)) [m] := by
    refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · obtain ⟨c, hc, hcv⟩ := List.mem_map.mp hm1
      exact List.ne_nil_of_mem (a := c) (List.mem_filter.mpr ⟨List.mem_dedup.mpr hc, by simp [hcv]⟩)
    · intro s hs
      obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs
      refine ⟨List.mem_dedup.mp hs1, [s], by simp [walks, List.mem_dedup.mp hs1], by simp_all, by simp⟩
    · intro w hw hv
      simp only [walks, List.mem_map] at hw
      obtain ⟨c, hc, rfl⟩ := hw
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
      simp [List.mem_filter, List.mem_dedup, hc, hv]
    · intro w hw
      simp only [walks, List.mem_map] at hw
      obtain ⟨c, hc, rfl⟩ := hw
      have := hm2 (val c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      simp only [List.map_cons, List.map_nil, List.cons_lt_cons_iff, List.not_lt_nil, and_false, or_false]
      omega
  have := lexWalkGo_spec cells step val hstep (k - 1) 1 _ _ (le_refl 1) hinv
  rw [show 1 + (k - 1) = k by omega] at this
  unfold lexMinWalk
  rw [if_neg (by omega)]
  exact this

/-- among the numbers below `a * c`, exactly `c` leave remainder `r` on division by `a` -/
theorem count_mod_range (a c r : Nat) (hr : r < a) :
    ((List.range (a * c)).filter (fun m => decide (m % a = r))).length = c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, List.range_add, List.filter_append, List.length_append, ih, List.filter_map, List.length_map]
    have : ((List.range a).filter ((fun m => decide (m % a = r)) ∘ (a * c + ·))).length = 1 := by
      rw [List.filter_congr (q := fun j => decide (j = r))]
      · rw [List.filter_eq, List.length_replicate, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hr)]
      · intro j hj
        have hj := List.mem_range.mp hj
        simp only [Function.comp, decide_eq_decide]
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [this]

/-- the n-digit numbers (n ≥ 2, `M = 10^(n-2)`) that start or end with 1: 18·10^(n-2) of them -/
theorem count_starts_ends_one (M : Nat) (hM : 1 ≤ M) :
    ((List.range (10 * (10 * M))).filter
      (fun m => decide (10 * M ≤ m ∧ (m / (10 * M) = 1 ∨ m % 10 = 1)))).length = 18 * M := by
  rw [show 10 * (10 * M) = 10 * M + (10 * M + 10 * (8 * M)) by ring, List.range_add, List.range_add,
    List.map_append, List.map_map, List.filter_append, List.filter_append, List.length_append, List.length_append,
    List.filter_map, List.filter_map, List.length_map, List.length_map]
  have h1 : (List.range (10 * M)).filter (fun m => decide (10 * M ≤ m ∧ (m / (10 * M) = 1 ∨ m % 10 = 1))) = [] := by
    rw [List.filter_eq_nil_iff]; intro m hm; have := List.mem_range.mp hm; simp; omega
  have h2 : ((List.range (10 * M)).filter
      ((fun m => decide (10 * M ≤ m ∧ (m / (10 * M) = 1 ∨ m % 10 = 1))) ∘ (10 * M + ·))).length = 10 * M := by
    rw [List.filter_eq_self.mpr, List.length_range]
    intro j hj; have := List.mem_range.mp hj
    simp only [Function.comp, decide_eq_true_eq]
    refine ⟨by omega, Or.inl ?_⟩
    rw [Nat.add_comm, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt this]
  have h3 : ((List.range (10 * (8 * M))).filter
      ((fun m => decide (10 * M ≤ m ∧ (m / (10 * M) = 1 ∨ m % 10 = 1))) ∘ ((10 * M + ·) ∘ (10 * M + ·)))).length
        = 8 * M := by
    rw [List.filter_congr (q := fun j => decide (j % 10 = 1)), count_mod_range 10 (8 * M) 1 (by omega)]
    intro j hj
    have := List.mem_range.mp hj
    simp only [Function.comp, decide_eq_decide]
    have hd : (10 * M + (10 * M + j)) / (10 * M) ≠ 1 := by
      intro h
      have : 2 ≤ (10 * M + (10 * M + j)) / (10 * M) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    have hm : (10 * M + (10 * M + j)) % 10 = j % 10 := by omega
    constructor
    · rintro ⟨_, h | h⟩
      · exact absurd h hd
      · omega
    · intro h; exact ⟨by omega, Or.inr (by omega)⟩
  rw [h1, h2, h3]; simp; ring

/-- the count of the n-digit numbers that start or end with 1, as a closed form -/
theorem starts_ends_one (n : Nat) (hn : 1 ≤ n) :
    ((List.range (10 ^ n)).filter
      (fun m => decide (10 ^ (n - 1) ≤ m ∧ (m / 10 ^ (n - 1) = 1 ∨ m % 10 = 1)))).length
      = if n = 1 then 1 else 18 * 10 ^ (n - 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    decide
  · rw [if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have := count_starts_ends_one (10 ^ k) (Nat.one_le_pow _ _ (by norm_num))
    rw [show 10 ^ (k + 2) = 10 * (10 * 10 ^ k) by ring, show k + 2 - 1 = k + 1 by omega,
      show 10 ^ (k + 1) = 10 * 10 ^ k by ring, show k + 2 - 2 = k by omega]
    exact this

/-! Number theory with efficient programs (2026-12-25): HumanEval states primality and divisors by trial division
up to `n`; `Nat.minFac` and `Nat.primeFactorsList` try divisors up to √n only, and `powMod` squares. -/

/-- primality as trial division by every number below `n` (how HumanEval states it); `decide (Nat.Prime n)` computes
it with `Nat.minFac`, trying divisors up to √n only -/
theorem prime_iff_trial (n : Nat) : Nat.Prime n ↔ (n ≥ 2 ∧ ∀ d, d < n → d ≥ 2 → n % d ≠ 0) := by
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd hd2 hmod => ?_⟩
    have := h d hd (Nat.dvd_of_mod_eq_zero hmod)
    omega
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hdvd => ?_⟩
    rcases Nat.lt_or_ge m 2 with h' | h'
    · interval_cases m
      · rw [Nat.zero_dvd] at hdvd; omega
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (h m hm h')

theorem prime_iff_range'_all (n : Nat) (hn : n ≥ 2) :
    Nat.Prime n ↔ (List.range' 2 (n - 2)).all (fun k => decide (n % k ≠ 0)) = true := by
  rw [prime_iff_trial, List.all_eq_true]
  simp only [List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩ x ⟨i, hi, rfl⟩
    exact h _ (by omega) (by omega)
  · intro h
    refine ⟨hn, fun d hd hd2 => h d ⟨d - 2, by omega, by omega⟩⟩

/-- the largest proper divisor of `n > 1`: `n / minFac n` (minFac tries divisors up to √n) -/
theorem div_minFac_largest (n : Nat) (hn : n > 1) :
    n / n.minFac > 0 ∧ n / n.minFac < n ∧ n % (n / n.minFac) = 0 ∧
      ∀ d, d < n → n / n.minFac < d → n % d ≠ 0 := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp2 := hp.two_le
  have hdvd := Nat.minFac_dvd n
  obtain ⟨q, hq⟩ := hdvd
  have hpos : 0 < n.minFac := by omega
  have hqd : n / n.minFac = q := by nth_rewrite 1 [hq]; exact Nat.mul_div_cancel_left q hpos
  rw [hqd]
  have hq0 : q > 0 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.mul_zero] at hq; omega
    · exact h
  refine ⟨hq0, by nlinarith, by rw [hq]; simp, ?_⟩
  intro d hd hqd' hmod
  obtain ⟨e, he⟩ := Nat.dvd_of_mod_eq_zero hmod
  have he2 : e ≥ 2 := by
    rcases Nat.lt_or_ge e 2 with h | h
    · interval_cases e <;> simp at he <;> omega
    · exact h
  have hle := Nat.minFac_le_of_dvd (n := n) he2 (Dvd.intro_left d he.symm)
  nlinarith [Nat.mul_le_mul_left d hle, Nat.mul_lt_mul_of_pos_right hqd' hpos]

/-- the largest prime factor of `n > 1`, from its prime factorization (`Nat.primeFactorsList`: about √n steps) -/
theorem maxPrimeFactor_spec (n : Nat) (hn : n > 1) :
    Nat.Prime ((Nat.primeFactorsList n).foldl max 0) ∧ (Nat.primeFactorsList n).foldl max 0 ∣ n ∧
      ∀ q, Nat.Prime q → q ∣ n → q ≤ (Nat.primeFactorsList n).foldl max 0 := by
  have hne : Nat.primeFactorsList n ≠ [] := by
    intro h
    rw [Nat.primeFactorsList_eq_nil] at h
    omega
  have key : ∀ (l : List Nat) (b : Nat), (l.foldl max b = b ∨ l.foldl max b ∈ l) ∧ b ≤ l.foldl max b ∧
      ∀ x ∈ l, x ≤ l.foldl max b := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons y r ih =>
      intro b
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      obtain ⟨h1, h2, h3⟩ := ih (max b y)
      refine ⟨?_, by omega, by omega, h3⟩
      rcases h1 with h1 | h1
      · rw [h1]; rcases Nat.le_total b y with hb | hb
        · right; left; omega
        · left; omega
      · right; right; exact h1
  obtain ⟨h1, _, h3⟩ := key (Nat.primeFactorsList n) 0
  have hmem : (Nat.primeFactorsList n).foldl max 0 ∈ Nat.primeFactorsList n := by
    rcases h1 with h1 | h1
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      have := h3 x hx
      have := (Nat.prime_of_mem_primeFactorsList hx).two_le
      omega
    · exact h1
  refine ⟨Nat.prime_of_mem_primeFactorsList hmem, Nat.dvd_of_mem_primeFactorsList hmem, ?_⟩
  intro q hq hqn
  exact h3 q ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hqn⟩)

/-- `a` is a product of three primes iff its prime factorization has three entries -/
theorem three_primes_iff (a : Nat) :
    (∃ p, p < a + 1 ∧ ∃ q, q < a + 1 ∧ ∃ r, r < a + 1 ∧ p * q * r = a ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r) ↔
      (Nat.primeFactorsList a).length = 3 := by
  constructor
  · rintro ⟨p, _, q, _, r, _, rfl, hp, hq, hr⟩
    have hperm := Nat.primeFactorsList_unique (n := p * q * r) (l := [p, q, r]) (by simp [Nat.mul_assoc])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    rw [← hperm.length_eq]; rfl
  · intro h
    match hl : Nat.primeFactorsList a, h with
    | [p, q, r], _ =>
      have ha : a ≠ 0 := by intro h0; rw [h0, Nat.primeFactorsList_zero] at hl; simp at hl
      have hprod := Nat.prod_primeFactorsList ha
      rw [hl] at hprod
      simp only [List.prod_cons, List.prod_nil, Nat.mul_one] at hprod
      have hp := Nat.prime_of_mem_primeFactorsList (show p ∈ Nat.primeFactorsList a by rw [hl]; simp)
      have hq := Nat.prime_of_mem_primeFactorsList (show q ∈ Nat.primeFactorsList a by rw [hl]; simp)
      have hr := Nat.prime_of_mem_primeFactorsList (show r ∈ Nat.primeFactorsList a by rw [hl]; simp)
      have := hp.two_le; have := hq.two_le; have := hr.two_le
      have h1 := Nat.mul_le_mul_left p (Nat.mul_le_mul hq.two_le hr.two_le)
      have h2 := Nat.mul_le_mul_right (q * r) hp.two_le
      have h3 := Nat.mul_le_mul_left q hr.two_le
      have h4 := Nat.mul_le_mul_right r hq.two_le
      refine ⟨p, by omega, q, by omega, r, by omega, by rw [← hprod]; ring, hp, hq, hr⟩

/-- `b ^ e % m` by repeated squaring: about log e steps -/
def powMod (b e m : Nat) : Nat :=
  if e = 0 then 1 % m else
    let h := powMod b (e / 2) m
    if e % 2 = 0 then h * h % m else h * h % m * b % m
termination_by e
decreasing_by omega

theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [powMod]
    split
    · subst_vars; simp
    · have h := ih (e / 2) (by omega)
      simp only [h]
      rcases Nat.mod_two_eq_zero_or_one e with he | he
      · rw [if_pos he, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
      · rw [if_neg (by omega), ← Nat.mul_mod, ← pow_add, Nat.mod_mul_mod, ← pow_succ,
          show e / 2 + e / 2 + 1 = e by omega]


/-! Searches bounded by a root or a logarithm instead of the input (2026-12-25). -/

/-- a cube root need not be searched beyond √m + 1 -/
theorem cube_search (m : Nat) :
    (∃ k, k < m + 2 ∧ k ^ 3 = m) ↔ (List.range (Nat.sqrt m + 2)).any (fun k => decide (k ^ 3 = m)) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨k, List.mem_range.mpr ?_, by simpa using hk⟩
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · omega
    · have hkk : k * k ≤ m := by
        calc k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ hpos
          _ = m := by rw [← hk]; ring
      have := Nat.le_sqrt.mpr hkk
      omega
  · rintro ⟨k, hk, hk3⟩
    have := List.mem_range.mp hk
    refine ⟨k, ?_, by simpa using hk3⟩
    have := Nat.sqrt_le_self m
    omega

/-- an exponent of 2 need not be searched beyond log₂ n (for any `f` computing powers of 2) -/
theorem pow2_search (n : Int) (f : Nat → Int) (hf : ∀ x, f x = 2 ^ x) :
    (∃ x : Nat, f x = n ∧ n > 0) ↔
      (List.range (Nat.log 2 n.toNat + 1)).any (fun x => decide (f x = n ∧ n > 0)) = true := by
  constructor
  · rintro ⟨x, hx, hn⟩
    rw [List.any_eq_true]
    refine ⟨x, List.mem_range.mpr ?_, by simpa using ⟨hx, hn⟩⟩
    rw [hf] at hx
    have h2 : ((2 ^ x : Nat) : Int) = n := by rw [← hx]; push_cast; ring
    have h3 : n.toNat = 2 ^ x := by omega
    have hl : Nat.log 2 n.toNat = x := by rw [h3]; exact Nat.log_pow (by norm_num) x
    omega
  · intro h
    obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
    exact ⟨x, by simpa using hx⟩


/-- an exponent need not be searched beyond log₂ |x| + 2 -/
theorem pow_search_int (x n : Int) :
    (∃ k, k < x.natAbs + 3 ∧ 1 ≤ k ∧ n ^ k = x) ↔ (∃ k, k < Nat.log 2 x.natAbs + 3 ∧ 1 ≤ k ∧ n ^ k = x) := by
  constructor
  · rintro ⟨k, _, hk1, hk⟩
    by_cases hn : 2 ≤ n.natAbs
    · refine ⟨k, ?_, hk1, hk⟩
      have h1 : n.natAbs ^ k = x.natAbs := by rw [← hk, Int.natAbs_pow]
      have h2 : 2 ^ k ≤ x.natAbs := h1 ▸ Nat.pow_le_pow_left hn k
      have := Nat.le_log_of_pow_le (by norm_num) h2
      omega
    · rcases (show n = 0 ∨ n = 1 ∨ n = -1 by omega) with rfl | rfl | rfl
      · refine ⟨1, by omega, le_refl _, ?_⟩
        rw [zero_pow (by omega)] at hk; rw [← hk]; norm_num
      · refine ⟨1, by omega, le_refl _, ?_⟩
        rw [one_pow] at hk; rw [← hk]; norm_num
      · rcases Nat.even_or_odd k with he | ho
        · refine ⟨2, by omega, by omega, ?_⟩
          rw [he.neg_one_pow] at hk; rw [← hk]; norm_num
        · refine ⟨1, by omega, le_refl _, ?_⟩
          rw [ho.neg_one_pow] at hk; rw [← hk]; norm_num
  · rintro ⟨k, hk, hk1, h⟩
    refine ⟨k, ?_, hk1, h⟩
    have : Nat.log 2 x.natAbs ≤ x.natAbs := by
      rcases Nat.eq_zero_or_pos x.natAbs with h0 | hp
      · simp [h0]
      · exact le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_log_le_self 2 hp.ne')
    omega


/-- the exponent search of `pow_search_int` with any bound between log₂ |x| + 1 and |x| + 3 -/
theorem pow_search_int_le (x n : Int) (B : Nat) (h1 : Nat.log 2 x.natAbs + 1 ≤ B) (h2 : 2 ≤ B)
    (hx : x ≠ 1 ∨ 3 ≤ B) (h3 : B ≤ x.natAbs + 3) :
    (∃ k, k < x.natAbs + 3 ∧ 1 ≤ k ∧ n ^ k = x) ↔ (∃ k, k < B ∧ 1 ≤ k ∧ n ^ k = x) := by
  constructor
  · rintro ⟨k, _, hk1, hk⟩
    by_cases hn : 2 ≤ n.natAbs
    · refine ⟨k, ?_, hk1, hk⟩
      have e1 : n.natAbs ^ k = x.natAbs := by rw [← hk, Int.natAbs_pow]
      have e2 : 2 ^ k ≤ x.natAbs := e1 ▸ Nat.pow_le_pow_left hn k
      have := Nat.le_log_of_pow_le (by norm_num) e2
      omega
    · rcases (show n = 0 ∨ n = 1 ∨ n = -1 by omega) with rfl | rfl | rfl
      · refine ⟨1, by omega, le_refl _, ?_⟩
        rw [zero_pow (by omega)] at hk; rw [← hk]; norm_num
      · refine ⟨1, by omega, le_refl _, ?_⟩
        rw [one_pow] at hk; rw [← hk]; norm_num
      · rcases Nat.even_or_odd k with he | ho
        · rw [he.neg_one_pow] at hk
          rcases hx with hx | hx
          · exact absurd hk.symm hx
          · exact ⟨2, by omega, by omega, by rw [← hk]; norm_num⟩
        · refine ⟨1, by omega, le_refl _, ?_⟩
          rw [ho.neg_one_pow] at hk; rw [← hk]; norm_num
  · rintro ⟨k, hk, hk1, h⟩
    exact ⟨k, by omega, hk1, h⟩

theorem log2_le_self (m : Nat) : Nat.log 2 m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h0 | hp
  · simp [h0]
  · exact le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_log_le_self 2 hp.ne')

/-- `n` is a power of `b` iff one below any bound above log_b n is -/
theorem exists_pow_iff_range (b n B : Nat) (hb : 2 ≤ b) (hB : Nat.log b n < B) :
    (∃ m, n = b ^ m) ↔ (List.range B).any (fun m => decide (b ^ m = n)) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m, List.mem_range.mpr ?_, by simp⟩
    rw [Nat.log_pow (by omega)] at hB; exact hB
  · rintro ⟨m, _, hm⟩
    exact ⟨m, (of_decide_eq_true hm).symm⟩


theorem foldl_max_sorted (l : List Nat) (h : l.Pairwise (· ≤ ·)) (hne : l ≠ []) :
    ∀ b, (∀ x ∈ l, b ≤ x) → l.foldl max b = l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    intro b hb
    rw [List.foldl_cons, show max b x = x from Nat.max_eq_right (hb x (by simp))]
    cases t with
    | nil => simp
    | cons y r =>
      have ht : y :: r ≠ [] := by simp
      rw [ih (List.pairwise_cons.mp h).2 ht x (List.pairwise_cons.mp h).1, List.getLast_cons ht]

/-- the last prime factor (the list is sorted) is the largest -/
theorem lastPrimeFactor_eq (n : Nat) (hn : n > 1) :
    (Nat.primeFactorsList n)[(Nat.primeFactorsList n).length - 1]! = (Nat.primeFactorsList n).foldl max 0 := by
  have hne : Nat.primeFactorsList n ≠ [] := by
    intro h; rw [Nat.primeFactorsList_eq_nil] at h; omega
  have hs : (Nat.primeFactorsList n).Pairwise (· ≤ ·) := by
    first | exact (Nat.primeFactorsList_sorted n).pairwise | exact Nat.primeFactorsList_sorted n | exact List.sortedLE_iff_pairwise.mp (Nat.primeFactorsList_sorted n)
  rw [foldl_max_sorted _ hs hne 0 (fun _ _ => Nat.zero_le _), List.getLast_eq_getElem,
    getElem!_pos _ _ (by have := List.length_pos_of_ne_nil hne; omega)]

/-- fifteen times the sum of the fourth powers of the first n odd numbers (closed form, by induction) -/
theorem sum_odd_fourth_int (n : Nat) :
    ((n : Int) * (2 * n + 1) * (7 + 24 * n ^ 3 - 12 * n ^ 2 - 14 * n)) =
      15 * ((List.range n).map (fun i : Nat => (2 * (i : Int) + 1) ^ 4)).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linear_combination ih

/-- the closed form of the sum of the fourth powers of the first n odd numbers is divisible by 15 -/
theorem sum_odd_fourth_dvd (n : Nat) : 15 ∣ n * (2 * n + 1) * (7 + 24 * n ^ 3 - 12 * n ^ 2 - 14 * n) := by
  have h : 12 * n ^ 2 + 14 * n ≤ 7 + 24 * n ^ 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
      nlinarith [h3, hn, Nat.mul_le_mul hn hn]
  have h1 : 12 * n ^ 2 ≤ 7 + 24 * n ^ 3 := by omega
  have h2 : 14 * n ≤ 7 + 24 * n ^ 3 - 12 * n ^ 2 := by omega
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  have := sum_odd_fourth_int n
  exact ⟨_, by linarith⟩

-- steps gpt-4.1 wrote correctly and the prover left open (2026-12-31): an element appended to a list, a running
-- maximum / minimum, the argmin of a ``foldl``, the closest pair of a sorted list, a list cut into chunks of k
theorem forall_lt_append_one {α : Type} [Inhabited α] {P : ℕ → α → Prop} (acc : List α) (v : α) (n : ℕ)
    (hn : acc.length = n) (h : ∀ j, j < n → P j acc[j]!) (hv : P n v) :
    ∀ j, j < n + 1 → P j (acc ++ [v])[j]! := by
  subst hn
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h1
  · have : (acc ++ [v])[j]! = acc[j]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append, h1]
    rw [this]; exact h j h1
  · subst h1
    have : (acc ++ [v])[acc.length]! = v := by simp [List.getElem!_eq_getElem?_getD]
    rw [this]; exact hv

theorem running_max_step {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (i : ℕ) (m : α) (hi : i < l.length)
    (h : m ∈ l.take i ∧ ∀ x ∈ l.take i, x ≤ m) :
    max m l[i]! ∈ l.take (i + 1) ∧ ∀ x ∈ l.take (i + 1), x ≤ max m l[i]! := by
  have e : l.take (i + 1) = l.take i ++ [l[i]!] := by
    rw [List.take_succ_eq_append_getElem hi, getElem!_pos l i hi]
  rw [e]
  refine ⟨?_, ?_⟩
  · rcases max_choice m l[i]! with h1 | h1 <;> rw [h1] <;> simp [h.1]
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · exact le_max_of_le_left (h.2 x h1)
    · rw [List.mem_singleton.mp h1]; exact le_max_right m _

theorem running_min_step {α : Type} [LinearOrder α] [Inhabited α] (l : List α) (i : ℕ) (m : α) (hi : i < l.length)
    (h : m ∈ l.take i ∧ ∀ x ∈ l.take i, m ≤ x) :
    min m l[i]! ∈ l.take (i + 1) ∧ ∀ x ∈ l.take (i + 1), min m l[i]! ≤ x := by
  have e : l.take (i + 1) = l.take i ++ [l[i]!] := by
    rw [List.take_succ_eq_append_getElem hi, getElem!_pos l i hi]
  rw [e]
  refine ⟨?_, ?_⟩
  · rcases min_choice m l[i]! with h1 | h1 <;> rw [h1] <;> simp [h.1]
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · exact min_le_of_left_le (h.2 x h1)
    · rw [List.mem_singleton.mp h1]; exact min_le_right m _

theorem foldl_argmin_spec {α β : Type} [LinearOrder β] (key : α → β) (l : List α) (a : α) :
    (l.foldl (fun acc p => if key p < key acc then p else acc) a) ∈ a :: l ∧
      ∀ x ∈ a :: l, key (l.foldl (fun acc p => if key p < key acc then p else acc) a) ≤ key x := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldl_cons]
    have h := ih (if key b < key a then b else a)
    refine ⟨?_, ?_⟩
    · have := h.1
      split_ifs at this ⊢ <;> simp only [List.mem_cons] at this ⊢ <;> tauto
    · have h0 := h.2 _ List.mem_cons_self
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · refine h0.trans ?_; split_ifs with c <;> [exact c.le; exact le_rfl]
      · refine h0.trans ?_; split_ifs with c <;> [exact le_rfl; exact not_lt.mp c]
      · exact h.2 x (List.mem_cons_of_mem _ hx)

theorem closest_adjacent_of_sorted (l : List ℚ) (k : ℕ) (hk : k + 1 < l.mergeSort.length)
    (hmin : ∀ j, j + 1 < l.mergeSort.length → l.mergeSort[k + 1]! - l.mergeSort[k]! ≤ l.mergeSort[j + 1]! - l.mergeSort[j]!) :
    (∃ j, j < l.length ∧ ∃ i, i < j ∧ ((l.mergeSort[k]! = l[i]! ∧ l.mergeSort[k + 1]! = l[j]!) ∨
        (l.mergeSort[k]! = l[j]! ∧ l.mergeSort[k + 1]! = l[i]!))) ∧
      l.mergeSort[k]! ≤ l.mergeSort[k + 1]! ∧
      ∀ j, j < l.length → ∀ i, i < j → l.mergeSort[k + 1]! - l.mergeSort[k]! ≤ |l[i]! - l[j]!| := by
  have hp : l.mergeSort.Perm l := List.mergeSort_perm l _
  have hs : l.mergeSort.Pairwise (fun a b => a ≤ b) := by
    have := List.pairwise_mergeSort (le := fun a b : ℚ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
      (fun a b => by simpa using le_total a b) l
    simpa using this
  generalize l.mergeSort = s at *
  have hle : ∀ i j, i < j → j < s.length → s[i]! ≤ s[j]! := fun i j h1 h2 => by
    have := List.pairwise_iff_getElem.mp hs i j (by omega) h2 h1
    rwa [getElem!_pos s i (by omega), getElem!_pos s j h2]
  have key : ∀ (R : ℚ → ℚ → Prop), (∀ a b, R a b → R b a) →
      ((∀ i j, i < j → j < s.length → R s[i]! s[j]!) ↔ ∀ i j, i < j → j < l.length → R l[i]! l[j]!) := by
    intro R hR
    have conv : ∀ t : List ℚ, (t.Pairwise R ↔ ∀ i j, i < j → j < t.length → R t[i]! t[j]!) := fun t => by
      rw [List.pairwise_iff_getElem]
      constructor
      · intro h i j h1 h2
        have := h i j (by omega) h2 h1
        rwa [getElem!_pos t i (by omega), getElem!_pos t j h2]
      · intro h i j h1 h2 h3
        have := h i j h3 h2
        rwa [getElem!_pos t i h1, getElem!_pos t j h2] at this
    rw [← conv, ← conv]
    exact hp.pairwise_iff (fun {a b} => hR a b)
  refine ⟨?_, hle k (k + 1) (by omega) hk, ?_⟩
  · by_contra hc
    push_neg at hc
    have := (key (fun a b => ¬ ((s[k]! = a ∧ s[k + 1]! = b) ∨ (s[k]! = b ∧ s[k + 1]! = a)))
      (fun a b h => by tauto)).mpr (fun i j h1 h2 => by have := hc j h2 i h1; tauto) k (k + 1) (by omega) hk
    exact this (Or.inl ⟨rfl, rfl⟩)
  · intro j hj i hij
    refine (key (fun a b => s[k + 1]! - s[k]! ≤ |a - b|) (fun a b h => by rwa [abs_sub_comm])).mp ?_ i j hij hj
    intro i j h1 h2
    have a1 := hmin i (by omega)
    have a2 : s[i + 1]! ≤ s[j]! := by
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact hle _ _ h h2
      · rw [show j = i + 1 by omega]
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

theorem chunks_step {α : Type} (k : ℕ) (hk : 0 < k) (l : List α) (h : l ≠ []) :
    (List.range' 0 ((l.length + (k - 1)) / k) k).map (fun i => (l.drop i).take k) =
      l.take k :: (List.range' 0 (((l.drop k).length + (k - 1)) / k) k).map (fun i => ((l.drop k).drop i).take k) := by
  have hl : 0 < l.length := List.length_pos_iff.mpr h
  have e : (l.length + (k - 1)) / k = ((l.drop k).length + (k - 1)) / k + 1 := by
    rw [List.length_drop]
    rcases Nat.le_total k l.length with h1 | h1
    · rw [← Nat.add_div_right _ hk]; congr 1; omega
    · rw [show l.length - k = 0 by omega, Nat.div_eq_of_lt (by omega : 0 + (k - 1) < k)]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [e, List.range'_succ, List.map_cons, List.drop_zero]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [List.drop_drop]

end Refine
'''

#: The lemmas that the cascade passes to ``simp_all``. ``mem_iff_idx`` is left out: it would rewrite every membership,
#: including those a specification states on purpose. ``-List.take_append_getElem`` removes a core simp lemma that folds
#: ``l.take i ++ [l[i]]`` back into ``l.take (i + 1)``: with ``take_succ_bang`` unfolding it, ``simp`` loops (found with
#: ``set_option trace.Meta.Tactic.simp.rewrite true``).
SIMP_SET = ", ".join([f"Refine.{name}" for name in (
    "forall_mem_iff_idx", "exists_mem_iff_idx", "getElem_bang_mem", "getElem_bang_mem_take", "head_mem_take_one", "string_length_mk", "string_toList_mk", "filter_take_succ_bang", "sorted_filter_range", "take_succ_bang", "sum_take_succ_bang", "head_bang_eq",
    "getElem_bang_append_lt", "getElem_bang_append_length", "exists_le_succ", "forall_le_succ",
    "take_string_length", "forall_mem_toList_iff_idx", "exists_mem_toList_iff_idx", "forall_mem_array_iff_idx",
    "exists_mem_array_iff_idx", "getElem_bang_map_range", "mem_dedup_mergeSort", "mergeSort_isPerm", "isPerm_mergeSort", "mem_mergeSort'", "length_filter_range_succ", "filter_mergeSort_key_int", "filter_mergeSort_key_nat", "gather_scatter2", "gather_scatter3", "map_toList_mk", "map_comp_toList_mk", "foldl_int_add", "arr_foldl_push_filter", "arr_all_foldl_push_filter", "idxOf_filter_ne_append", "filter_ne_append_filter_eq_perm", "reverse_isPerm", "asString_toList'", "asString_length'", "append_mk_toList", "append_mk_length", "append_mk_eq")] + ["String.length_toList", "List.range_succ", "-List.take_append_getElem", "-List.getElem!_eq_getElem?_getD"])

NAMES = ("primeFactorsList_spec", "trial_div_skip", "trial_div_step", "round_sqrt_hundredths_if", "round_nearest_of", "mode_pairs_gen", "count_le_max_get", "slice_sum_succ", "kadane_min_step", "groups_flatten_bal", "groups_step_close", "groups_step_open", "groups_exit", "foldl_ifmin_facts", "foldl_ifmin_head", "mode_pairs_spec", "count_le_foldl_max", "first_nonfirst_facts", "alist_find_some", "alist_find_none", "fold_insert_spec", "sum_range_bang", "sum_range_rotate", "circuit_total", "circuit_none", "second_occ_spec", "first_dup_facts", "first_dup_all", "sq_window_decide", "second_occ_findIdx", "max_get_spec", "mem_windows", "mem_pairs_lt", "pairs_lt_sorted", "find_pairs_first", "zipIdx_take_all_drop", "drop_take_all", "all_all_ne_of_no_index", "mem_drop_bang", "find_range_first", "map_factorization_eq_padic", "forall_mem_iff_idx", "exists_mem_iff_idx", "getElem_bang_mem", "getElem_bang_mem_take", "head_mem_take_one", "string_length_mk", "string_toList_mk", "filter_take_succ_bang", "sorted_filter_range", "mem_iff_idx", "take_succ_bang", "sum_take_succ_bang", "head_bang_eq",
         "getElem_bang_append_lt", "getElem_bang_append_length", "exists_le_succ", "forall_le_succ", "take_string_length",
         "toList_getElem_bang", "forall_mem_toList_iff_idx", "exists_mem_toList_iff_idx", "forall_mem_array_iff_idx",
         "exists_mem_array_iff_idx", "forall_mem_drop_iff", "exists_mem_drop_iff", "forall_mem_take_iff", "arr_all_take_iff", "arr_all_drop_iff", "sorted_arr_le", "foldl_max_facts", "maxlist_nat", "maxlist_int", "allsub_nil_mem", "allsub_nil_mem_arr", "allsub_rev_nil_mem", "longest_facts", "longest_spec", "maxlist_int_any", "maxlen_spec", "filter_pair_le", "count_pair_le", "find_some_of_any", "find_majority", "ts_inner_init", "ts_outer_init", "ts_inner_step", "ts_inner_exit", "ts_outer_step", "ts_lex_all", "ts_pairwise_none", "getElem_bang_map_range", "getElem_bang_append", "pairwise_le_nodup_lt", "dedup_mergeSort_strict", "mem_dedup_mergeSort", "foldl_max_mem_of_mem", "le_foldl_max", "start_le_foldl_max", "getElem_bang_zero_mem_take", "getElem_bang_zero_mem_take'", "getElem_bang_zero_mem_take_of_lt", "getElem_bang_cons", "getElem_bang_nil", "mergeSort_isPerm", "isPerm_mergeSort", "mergeSort_le_int", "mergeSort_ge_int", "mergeSort_le_nat", "mergeSort_key_le", "mergeSort_key_le_nat", "mergeSort_length'", "mem_mergeSort'", "mod_gcd_left", "mod_gcd_right", "mod_eq_zero_of_dvd'", "dvd_of_mod_eq_zero'", "le_of_dvd_pos", "mergeSort_ge_nat", "foldl_min_facts", "foldl_min_mem_of_mem", "foldl_min_le", "foldl_min_le_start", "le_gcd_of_mod_left", "le_gcd_of_mod_right", "mergeSort_perm'", "perm_mergeSort'", "filter_mergeSort_perm", "length_filter_range_succ", "count_take_succ", "countP_take_succ", "take_succ_getElem?", "pairwise_mergeSort_le_int", "pairwise_mergeSort_le_nat", "pairwise_mergeSort_ge_int", "pairwise_mergeSort_ge_nat", "pairwise_mergeSort_key_le", "filter_mergeSort_key", "filter_mergeSort_key_int", "filter_mergeSort_key_nat", "digitChar_toNat", "mem_toDigits_lt", "toDigits_all_digit", "toDigits_idx_digit", "foldl_toDigits", "foldl_toDigits'", "toDigits_head_ne_zero", "toDigits_getElem_zero_ne_zero", "prime_of_min_divisor", "not_dvd_div_of_not_dvd", "div_one_or_ge_of_min_divisor", "sorted_append_ge", "map_toList_mk", "map_comp_toList_mk", "count_flatten_eq", "rest_nil_of_counts", "flatten_eq_of_balanced", "closed_group_balanced", "closed_group_prefix", "closed_group_minimal", "open_group_extend", "open_group_extend_at", "filter_range_mod2", "filter_range_mod3", "gather_scatter2", "gather_scatter3", "mergeSort_le_int'", "mergeSort_le_nat'", "ite_ge_eq_max", "ite_gt_eq_max", "ite_le_eq_max", "ite_lt_eq_max", "ite_le_eq_min", "ite_lt_eq_min", "ite_ge_eq_min", "ite_gt_eq_min", "foldr_max_facts", "foldr_min_facts", "foldl_max_head_mem", "foldl_min_head_mem", "foldr_max_head_mem", "foldr_min_head_mem", "le_foldr_max", "foldr_min_le", "foldl_int_add", "pairwise_eq_of_all_eq_head", "pairwise_eq_of_all_eq_head_arr", "not_exists_sq_of_bounds", "sq_search_exit", "exists_sq_iff_of_bounds", "sorted_take_succ_all_lt", "sorted_drop_all_ge", "foldl_push_filter", "arr_foldl_push_filter", "idxOf_filter_le", "idxOf_append_not_mem", "idxOf_filter_ne_append", "filter_ne_append_filter_eq_perm", "eq_one_of_mul_pow_eq_pow", "pow_iff_of_factor", "mod_left_of_common_divisors", "mod_right_of_common_divisors", "le_of_common_divisors", "arr_all_foldl_push_filter",
         "reverse_isPerm", "sorted_reverse_of_ge", "sorted_reverse_take_mergeSort_ge", "reverse_eq_self_iff_idx", "reverse_beq_self_iff_idx", "reverse_eq_self_iff_idx'", "mergeSort_key_then_le",
         "toDigits2_facts", "toDigits2_all01", "foldl_toDigits2", "toDigits2_zero", "toDigits2_head", "toDigits_length_pos",
         "map_eq_self_of_all", "all_map_of_all", "getElem_bang_idxOf", "idxOf_lt_length'", "idxOf_lt_of_length_le", "mergeSort_key_then_not_lt", "mergeSort_key_then_le_prop", "mergeSort_key_then_not_lt_prop", "foldl_pair_count", "foldl_pair_count_fst", "foldl_pair_count_snd", "floor_add_half_spec", "asString_toList'", "asString_length'", "append_mk_toList", "append_mk_length", "append_mk_eq")

#: "Evaluation" rewrites only: an index into a construction becomes its value (``((range n).map f)[i]! = f i``). Unlike
#: ``SIMP_SET`` they do not unfold ``take (i + 1)`` or turn ``∀ x ∈ l`` into the index form (right for loop steps, wrong for a
#: closed-form value, where the library lemmas are stated over ``take (i + 1)`` and members): found on he_009, 2026-10-27.
EVAL_SET = ", ".join(["Refine.getElem_bang_map_range", "Refine.getElem_bang_append", "Refine.getElem_bang_cons", "Refine.getElem_bang_nil", "Refine.mergeSort_isPerm", "Refine.isPerm_mergeSort", "Refine.mem_mergeSort'", "Refine.mergeSort_length'", "Refine.mem_dedup_mergeSort", "Refine.toList_getElem_bang",
                      "Refine.append_mk_eq", "Refine.string_toList_mk", "Refine.string_length_mk", "List.length_map", "List.length_range", "Refine.foldl_int_add", "Refine.asString_toList'", "Refine.asString_length'",
                      "Refine.toDigits2_all01", "Refine.foldl_toDigits2", "Refine.toDigits2_head", "Refine.toDigits_length_pos",
                      "Refine.gather_scatter2", "Refine.gather_scatter3"])

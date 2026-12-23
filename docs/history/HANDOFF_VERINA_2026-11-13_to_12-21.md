# Handoff — 2026-11-14: Verina prover at 173/177 strict gold

> **Update 2026-12-21:** GPT-5.4 mini on the 78 Verina tasks it had never run: **64/78 verified** (USD 1.28), so
> **mini alone, L_spec joint: 140/177** (135 without the 5 tasks verified only with `--fitted`). Next: re-check mini's saved
> replies for its 42 failures on the current prover, [`HANDOFF_minireplay.md`](HANDOFF_minireplay.md). Details, failures and how to read the files: [`HANDOFF_mini78.md`](HANDOFF_mini78.md) §5.

**Update 2026-11-14 (read §10 first).** The owner chose to keep fixing the prover ("I need the best possible results").
Strict gold on Verina is now **173/177** (155 on 11-13). Two of the 18 new tasks (advanced_58, advanced_67) use tactics
labelled **TASK-SPECIFIC** in `engine.py`; without them the count is **171/177**. Regression samples all pass
(HumanEval 12/12, Verina 8/8, §10).
The gpt-5.4-mini joint failure advanced_11 was a prover gap (fixed; the model's own tree now proves).

## (earlier) Handoff — 2026-11-13: fix Verina before any paid run

Read [`HANDOFF.md`](HANDOFF.md) first for the setup, the layout and how HumanEval was fixed (§4–§5.3). This file covers
where the benchmark runs stand and what to do for Verina. **Everything is stopped.** No run is active and no Lean
process is running. No money has been spent since the $7.31 in §2.

**Status 2026-11-13:**
- Strict gold on Verina: **155/177 (88%)**, up from 126 after the §3 fix. Last commit with a gain: `1af4385`.
- HumanEval strict gold: still **150/159**. A HumanEval sample was re-checked after every change and always passed.
- Target before any paid run: the HumanEval level, about 94%, which is **~166/177**. That leaves **11 to go**.
- **Open decision for the owner (§8):** the 22 remaining failures each need a fact true of one task only. Either accept
  155 as Verina's ceiling (the recommendation), or keep adding task-specific lemmas, labelled as such.

§7 has the progress, §8 the remaining failures and the decision, and §9 the probe workflow used to find each fix.

## 1. Rules from the owner (binding)

- **No paid run until Verina is in a good state.** That means the strict gold run passes on Verina the way it does on
  HumanEval (150/159). The owner is out of credits.
- **A solved task is never re-run.** It stays a success for its configuration, and only failures are re-run.
- Each **configuration** is a branch (L_spec or direct Lean) with one model (joint) or two models (split), and covers
  both datasets.
- **Run order:** one configuration at a time, HumanEval and then Verina, before moving to the next configuration. Never
  start several configurations at once.
- **Gold re-checks run only on the failed tasks.** The one exception is the approved full strict gold run on Verina
  (§4, step 2), which is needed because Verina has never passed strictly.
- The model is **GPT-5.4 mini** (`--model openai:gpt-5.4-mini`) for every configuration.
- **Run at most one Lean process at a time** on a laptop. On a bigger machine you can run more if memory allows; each
  process holds about 3 GB.
- No `Co-Authored-By` or "Generated with Claude" lines in commits.

## 2. Status of each configuration (GPT-5.4 mini)

| # | configuration | HumanEval (159) | Verina (177) |
|---|---|---|---|
| 1 | L_spec, one model (joint) | **done: 147/159** (136 first run + 11 from re-running failures) | **stopped after 1 task** (verina_advanced_1 EXHAUSTED, $0.28), blocked by §3 |
| 2 | L_spec, two models (split) | 1 task so far (he_000 CERTIFIED; its fresh-process file check never ran) | — |
| 3 | direct Lean, one model | not started | — |
| 4 | direct Lean, two models | **not built**: `LeanAgent` only has a one-model mode | — |

- **Baseline (2026-11-11), no refinement:** one prompt per task, one attempt, no feedback. The model writes the Lean
  function body and passes only if it compiles and passes every test, with no proof.
  - **HumanEval: 122/163.** On the 159 L_spec tasks it is 121/159, against 147/159 *verified* for L_spec joint.
  - **Verina: 119/146** (basic 71/83, advanced 48/63).
  - The task sets are the tasks whose reference solution passes every test on our Lean (`lean_eval.py reference`).
  - Results are in `benchmarks/results/{humaneval,verina}/{gen,baseline}_gpt-5.4-mini.jsonl`. Cost $1.00.
  - Command:
    `FORMALLLM_MAX_BUDGET_USD=1.5 python benchmarks/lean_baseline.py generate|score --dataset D --config gpt-5.4-mini --rounds 1`.
- **Cost:** about **$7.31** of the $15 approved: $4.57 joint, $1.42 for re-runs, $0.04 split, $0.28 Verina,
  $1.00 baseline.
- **HumanEval joint failures:**
  - he_009, he_020 and he_090: the model could have solved them, but the prover could not close its loop or case;
  - he_001, 025, 059, 071, 087, 099, 111, 114 and 129: strict gold fails these too, so they are the ceiling.
- **Write-up:** [`benchmarks/results/lspec/failures_gpt-5.4-mini_joint.md`](benchmarks/results/lspec/failures_gpt-5.4-mini_joint.md).
- **Results:** `benchmarks/results/lspec/run_humaneval_openai-gpt-5.4-mini_ex2cross_{joint,fix1110_joint,fix1111_joint,split}.jsonl`.
- **Joint certificates:** the 136 `.lean` files from the joint run were lost. Rebuild them for free by replaying the
  saved trees: `--model gold --trees <results.jsonl>`.

## 3. Bug found: two tactics named `wit_search` (fixed, commit 80a20fe)

**Symptom.** Verina tasks fail with:

> the finished term was not accepted: invalid macro_rules alternative, multiple interpretations for pattern

This happens even on tasks whose gold steps all applied. In the partial strict gold run it hit 10 of 23 tasks:
advanced_15, 16, 17, 18, 19, 21, 22, 25, 26 and 27.

**Cause.**
- `VERINA_COMPAT` ([`FormalLLM/lean/dataset.py:91-104`](FormalLLM/lean/dataset.py#L91-L104)) declares
  `syntax "wit_search"` + `macro_rules`, a small witness search for existential **preconditions**. It is used by
  `task.precondition_proof` ([`task.py:34`](FormalLLM/lean/task.py#L34), [`task.py:222`](FormalLLM/lean/task.py#L222),
  [`evaluate.py:94`](FormalLLM/lean/evaluate.py#L94)).
- The HumanEval prover work (2026-11-09) added a second tactic with the same name: `macro "wit_search"` in the engine's
  library, [`engine.py:214-280`](FormalLLM/lean/engine.py#L214-L280).
- HumanEval has no compat prelude, so it never saw the clash. Every Verina environment holds both definitions.
- Every **proof** failure on Verina so far happened in this broken environment. Any obligation whose cascade reaches
  `wit_search` errors out instead of being tried. So the 13 "goal failed" tasks and the model's verina_advanced_1 run
  are not real evidence yet.

**Fix.** Rename the compat tactic, for example to `pre_wit_search`, in `VERINA_COMPAT` and in the two
`'wit_search' in ...compat` checks plus `precondition_proof`. Alternatively, drop it from the compat prelude and let
`precondition_proof` use the engine's `wit_search`.
- Keep [`retrieval.py:19`](FormalLLM/lean/retrieval.py#L19) (`NOISE`) in line with the new name.
- Then check that Verina tasks with existential preconditions still prove their precondition.
- The obligation cache keys include the task prelude, so changing the prelude invalidates old entries by itself.

## 4. Plan for Verina (as for HumanEval, HANDOFF.md §5.3)

1. **Fix §3.** Run strict gold on the 23 tasks already tried, `--only <those ids>`, to confirm the macro error is gone.
2. **Strict gold on all 177** (approved once):
   ```bash
   python benchmarks/lspec_run.py --dataset verina --model gold --tag v2 --attempts 1 --retractions 0
   ```
   Time: about 2–8 minutes per task here (72–518 s), so many hours on a laptop. Resume-safe: re-running the same command
   skips the rows already written.
3. **For each failure,** run gold with `--lemmas` on just that task. If it passes, the task is blocked only by the
   helper lemmas.
4. **Generalize the missing facts** into [`FormalLLM/lean/lemmas.py`](FormalLLM/lean/lemmas.py) as `Refine.*` lemmas,
   and add them to `NAMES`, plus `SIMP_SET`/`EVAL_SET` for rewrites. Then re-run strict gold **on the failures only**.
   - 97 of 177 Verina gold trees bring hand lemmas (188 in all) and 80 bring none. HumanEval: 49 of 159.
   - The lemma list, grouped by task, is in
     [`benchmarks/results/lspec/verina_hand_lemmas.txt`](benchmarks/results/lspec/verina_hand_lemmas.txt).
   - The families seen:

   | family | tasks (verina_advanced_* unless "basic") | in the library already? |
   |---|---|---|
   | mergeSort is sorted and a permutation (`Pairwise (· ≤ ·)` ∧ `isPerm`) | 16, 17, 48, 49, 50, 51, 81, basic_87, basic_22 | parts: `pairwise_mergeSort_le_int`, `mergeSort_isPerm`, `isPerm_mergeSort`; check the `∧` and `.toArray.toList` forms |
   | `find? p |>.getD d` with count facts: single number, majority, missing number, most frequent | 1, 11, 35, 36, 37, 54, 55 | `find_some_of_any`, `find_majority`, `count_pair_le`; need `filter (· = x)).length = count` |
   | bounded `∃` ⇔ `(range (n+1)).any …`: power of 4, power of 2, a digit 8 | 14, 20, 23 | no; needs a bound lemma (`m < b^m`) |
   | the spec states the brute force: subsequences, subarrays, LIS, LCS | 2, 3, 4, 24, 25, 27, 31–34, 43–46, 74, 75 | short hand proofs (~200 chars); likely unfold + `simp`/`decide` once §3 is fixed |
   | `foldl` arg-min/arg-max by key, `foldl max` | 12, 38, 71, 73, basic_33 | `foldl_max_facts`, `foldl_max_mem_of_mem`, `le_foldl_max`; arg-min by key is new |
   | loop facts (init/step/exit): two-sum, searches, prefix sums, run-length encoding | 8, 52, 53, 58, 67, 78, 79, 80, basic_24, 34, 40, 46, 47, 51, 54, 56, 60, 89, 90, 102, 108 | mostly task-specific; first see what the engine's shape tactics close after §3 |
   | arithmetic identities: sums of powers, div/mod, parity | basic_3, 7, 43, 66, 81 | `omega`/`ring`/`nlinarith`; Nat subtraction in basic_43 |
   | trivial: swap, kth element, filter | basic_4, 64, 91, 92, 93, 96 | should close already; if not, the cause is §3 |
   | task helpers defined with `let rec aux` (e.g. `filterlist`) | 1, 56, 5 | needs the helper = library function (`fl_eq`-style) by induction |

   - Verina gold trees are mostly a single `term` step whose hand lemma is the whole proof. If no general lemma can
     close a task, the alternative is a gold tree with more steps (cases, bind, loop) that the prover can close.
   - The gold tree only shows the task is reachable. The model picks its own steps.
5. **Keep HumanEval at 150.** After any library change, re-run strict gold on a sample of HumanEval tasks whose proofs
   use the changed area. That checks the change broke nothing; it is not a re-run of successes for scoring.
6. **Only then** propose the paid L_spec joint Verina run. Ask the owner first: give the cap and expect about $0.03 per
   easy task and up to $0.25 per exhausted one.
   ```bash
   python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --max-usd <cap> --paid-ok
   ```
   Use the watchdog from the earlier session. It stops the run when more than 70% of tasks fail (n ≥ 10), after
   6 failures in a row, or after 3 errors in a row. It is `benchmarks/watch_run.py <log> <results.jsonl> lspec_run.py`, run in the
   background next to the run. It is Windows-only as written, since it lists processes with PowerShell; on Linux or
   macOS, swap in `pgrep -f`.

## 5. Model-side notes from the one Verina task (verina_advanced_1)

- **Lean-style calls.** The model writes `getD 0` and `getD nums[0]` instead of `getD(0)`. The hint in `steps.py`
  catches it, but each slip costs a call. Consider repairing `x.m a` to `x.m(a)` for a single atomic argument, or a
  cheatsheet line for `getD`.
- **Bind depth.** It hit the 3-bind limit repeatedly (`bind x with count(x) == 1`). The refusal works, but the model
  keeps retrying bind instead of switching to a cases or term step.
- In the gold tree the whole program is one term, `(nums.find? (fun x => nums.count x = 1)).getD 0`. The model found
  that same term, so only the prover failed: missing lemmas, plus §3.

## 6. Files from this session

| file | what |
|---|---|
| `benchmarks/results/lspec/run_verina_gold_v1_joint.jsonl` | partial strict gold, 23 rows, **all invalid because of §3**; delete it after the fix and re-run as v2 |
| `benchmarks/results/lspec/run_verina_gold_strict1111_joint.jsonl` | strict gold on verina_advanced_1 alone: fails (also under §3) |
| `benchmarks/results/lspec/run_verina_openai-gpt-5.4-mini_ex2cross_joint.jsonl` | the model's 1 Verina row (EXHAUSTED); a failure, so it may be re-run after the fixes |
| `benchmarks/results/lspec/verina_hand_lemmas.txt` | the 188 Verina hand lemmas by task |
| `benchmarks/results/lspec/run_humaneval_openai-gpt-5.4-mini_ex2cross_split.jsonl` | split: he_000 CERTIFIED; its file check is still pending |

## 7. Verina strict gold progress (2026-11-11 to 11-13)

Every run is strict gold (`--model gold --attempts 1 --retractions 0`). A task counts only when the fresh-process file
check says SOLVED. Each fix run covers **only the tasks still failing**; HumanEval is checked after every change on a
sample of tasks whose proofs use the changed area.

| run (`run_verina_gold_<tag>_joint.jsonl`) | tasks run | solved | total | what changed |
|---|---|---|---|---|
| v2 | 177 | 126 | 126 | §3 fixed (`pre_wit_search`); counter-example search limited to maxSize 10 and 30 s |
| v2fix1 | 51 | 11 | 137 | max of a list (`maxlist_*`), bounded search `(range (n+1)).any` (`any_range_iff`, `le_pow_self'`), Nat polynomial, Pairwise |
| v2fix2 | 40 | 6 | 143 | flag split (two-sum: `pairsum_exists_of_count`, `ts_*`), arrays as lists, casts and index forms through implications, `sq_window_decide` |
| v2fix3 | 34 | 4 | 147 | `find?`-split: majority (`filter_le_half_or_eq`), missing number (`range_not_subset`, `missing_unique`); array/range quantifiers split at index 0 |
| v2fix4 | 30 | 2 | 149 | most frequent (`not_all_ne_max_dec`, `le_foldl_max`), precondition unfolded by name + index forms + `grind` |
| v2fix5 | 4 | 3 | 152 | index modulo the length (`getD_emod`, `getElem?_emod`), mergeSort result (`array_any_eq_iff_mem`), loop step with a Bool flag |
| v2fix6 | 1 | 1 | 153 | 2-D search: exit with a disjunctive invariant (`all_all_of_bang`), rows of a rectangular array (`rect_row_size`) |
| v2fix7 | 1 | 1 | 154 | maximum of a brute-force list of pairs (`foldl_max_pairs`, `foldl_max_filter_pairs`) with `zipIdx` quantifiers as indices (`pairwise_zipIdx_iff`, `zipIdx_all_iff`, `zipIdx_any_iff`) |
| v2fix8 | 3 | 1 | 155 | the task's recursive helpers recognised as library functions by signature (`Derivation._library_equations`: `pow` = `^`, a digit fold = `Nat.ofDigits`, a `let rec` filter = `List.filter`), then a bounded search for a power (`int_lt_pow`). advanced_1 and 5 get their equation but still need their task-specific rest |

HumanEval samples after each change (`run_humaneval_gold_recheck1112{,b,c,d,e,f,g}_joint.jsonl`): all solved every
time. The last two were 3/3 (he_009, 021, 120, after v2fix7) and 5/5 (he_038, 046, 055, 063, 079, after v2fix8).

All new tactics are in `Derivation._shape_tactics` ([`engine.py`](FormalLLM/lean/engine.py)), each gated on the shape of
the obligation (a word in the statement, the binder types, the obligation kind) and never on a task name. All new
lemmas are `Refine.*` in [`lemmas.py`](FormalLLM/lean/lemmas.py), each with a comment naming the task that first
needed it.

## 8. Remaining Verina failures (22)

None of these is a prover bug; each needs a proof the library does not have yet. Grouped by what is missing:

| family | tasks | what is missing |
|---|---|---|
| the spec is the brute force over subarrays/pairs, the program a `foldl max` over the same set | advanced_30, 38, 71 | the max-of-pairs tactic (v2fix7) gives the facts, but the spec also says the best streak cannot be extended (advanced_30: needs the witness shifted one left), or merges intervals (38), or compares strings by `toLex` (71) |
| sorted by a key, then `take` | advanced_76 (top-k frequent), basic_104 (map update) | `find?` on a list with unique keys through mergeSort and filter; Pairwise of a sort by key on `zipIdx` |
| `let rec`/recursive task helpers | advanced_1 (`filterlist`), 10 (`removePrimeFactor`, padicValNat), 24 (subsequences), 56 (`isSubsequence`), 62 (`ml`/`mr` in the spec) | the helper = a library function, by induction (`fl_eq` style) |
| loop exit with a task-specific fact | advanced_8 (gas station), 52 (min operations), 58 (ugly number), 67 (run-length decode), basic_89 (idxOf dedup), 102 (array two-sum with lex conditions) | per task. advanced_52 is proved by hand in the probe (take of reverse, `k = 0` when the result is 0) but not as a general tactic |
| arithmetic / digits | advanced_5 (add two numbers), basic_43 (Nat subtraction polynomial) | advanced_5 is proved by hand in the probe (task `listToNat` = `Nat.ofDigits 10`, then `Nat.digits_ofDigits`, `Nat.ofDigits_digits`, `Nat.getLast_digit_ne_zero`), not yet general. basic_43's loop step is proved by hand (below); the generic `omega`/`nlinarith` variant fails |
| `find?`/second occurrence | advanced_12 (first duplicate), 57 (next greater), 13 (chords), basic_27 (first repeated char) | `idxOf`/`findIdx?` facts. advanced_57's spec repeats the program per element, but its `match` on `find?` depends on the scrutinee, so `split`/`generalize`/`cases` all fail; needs a rewrite of the match first |

**Hand proofs found in the probe (not in the engine):**
- **basic_43** (loop step): saved in
  [`benchmarks/results/lspec/probe_hand/verina_basic_43__loop_step.lean`](benchmarks/results/lspec/probe_hand/verina_basic_43__loop_step.lean).
  It first proves that the Nat subtractions don't truncate (`12k² ≤ 7 + 24k³` and `14k ≤ 7 + 24k³ − 12k²`, for `k = i`
  and `k = i + 1`), then uses `zify` with those facts and `nlinarith`. Both facts are specific to this polynomial.
- **advanced_52** (loop exit): `take` of a `reverse`, and `k = 0` when the result is 0. The proof file was lost with the
  scratchpad; the facts are listed in the table above.
- **advanced_5**: the digit route in the table above. The equation `listToNat = Nat.ofDigits 10` is now found
  automatically (v2fix8); the rest is not.

**Assessment (2026-11-13).** Every general shape found so far is in the engine. Each of the 22 remaining tasks needs a
fact true of that task only: a specific polynomial never goes below zero, a streak shifted one place left is longer,
a two-step `match` reduces, a recursive helper equals a library function. Getting to ~166 would mean writing about 11
such proofs by hand into the library. That would raise the gold count, but it fits proofs to the test tasks. It
would not help the model run much either, because the model would only succeed if it chose the exact steps each lemma
was written for.

**Decision for the owner (open):**
1. **Accept 155/177 as Verina's ceiling** (recommended). Document the 22 failures with their reasons, as for the
   9 HumanEval ceiling failures (§2).
2. **Keep going with task-specific lemmas.** Label each one in `lemmas.py` as task-specific (not general), and report
   the count with and without them. This would take several more sessions.

**If option 2 is chosen**, the most tractable tasks next are:
- advanced_76 and basic_104 (sort by a key, then `take` or `find?`);
- the loop exits advanced_58 and 67;
- advanced_30 (shift the witness one place left).

The memory rule stands either way: no paid run is proposed until the owner says Verina is fixed.

## 9. Probe workflow (how each fix was found)

1. `python benchmarks/lean_probe.py dump <task ids>` writes each failing obligation as
   `benchmarks/results/lspec/probe/<task>__<obligation>.lean` (the statement with `sorry`).
2. `python benchmarks/lean_probe.py serve DIR` keeps one REPL with the lemma library and each task's definitions
   loaded, and runs every `DIR/<task>__*.lean` that appears, writing `.out` next to it (`OK` or the error). It is one
   Lean process: stop it (`touch DIR/STOP`) before any `lspec_run.py`. It loads `LEMMAS` once, so restart it after
   changing `lemmas.py`, or prepend the new lemmas to the probe file.
3. Write the candidate tactic into a copy of the dumped file (replace `sorry`). Use `done` at the end of each
   `first` alternative: a nested `(by …)` logs its error without failing, so `first` would wrongly accept it.
4. When it says `OK`, write the tactic without task names (use `{post}`, `{pre}`, `‹_›`, binder types) and add it to
   `_shape_tactics` with a gate on the obligation's shape. Then run strict gold on the failures only, and a HumanEval
   sample.


## 10. Prover fixes 2026-11-14 (strict gold 155 -> 172/177)

Runs (`benchmarks/results/lspec/run_verina_gold_<tag>_joint.jsonl`), each on the failing tasks only:

| run | tasks run | solved | total | new tactics (all in `Derivation._shape_tactics`, gated on the obligation's shape) |
|---|---|---|---|---|
| v2fix9 | 10 | 8 | 163 | unique count-1 element (1), argmin fold over a filter match (12), symmetric pair relation vs `Pairwise` (13), longest list via the post's `let rec` generator (24), digits round trip (5), partition by a predicate + library equations for count/subsequence functions (56), non-negative recursive accumulator (62), top-k by key from `eraseDups`+`mergeSort` (76) |
| v2fix10 | 6 | 5 | 168 | brute-force longest streak (30), first-hit search exit and its step (52, 8), next greater element (57), Nat-subtraction polynomial invariant (basic_43) |
| v2fix11 | 5 | 4 | 172 | argmax over indices (38), shortest-then-smallest by `toLex` (71), dedup keeping first occurrences (basic_89), **task-specific**: ugly numbers (58) |
| v2fix12 | 1 | 1 | 173 | **task-specific**: run-length encoding loop step (67) |

Also: the advanced_11 model route (majority named by `bind`, then returned) proves; `with_bound` no longer wraps
multi-line tactics (it broke their layout); `lean_probe.py` prints error line numbers.

**Still failing (4):** advanced_10 (prime exponents: `removePrimeFactor` = `n / p ^ padicValNat`), basic_27 (first
repeated char: `findIdx` on `zipIdx` = the found index), basic_102 (array two-sum with lexicographic conditions),
basic_104 (map update: `find?` on unique keys through `mergeSort`). Each needs a whole-task proof; the gold trees
already carry hand-written proofs for them (`lemmas` in `exports/all_derivations.json`), which strict gold excludes.

**Regression checks:** `run_humaneval_gold_recheck1114_joint.jsonl` (12 HumanEval tasks whose shapes hit the new gates)
and `run_verina_gold_recheck1114_joint.jsonl` (8 previously solved Verina tasks): 12/12 and 8/8.

## 11. gpt-oss-120b on Verina, L_spec joint (2026-11-15/16)

Same arm as GPT-5.4 mini (owner: one arm, L_spec joint). Results file
`run_verina_openai-gpt-oss-120b_ex2cross_v2_joint.jsonl`. Remote model, free (`~/.formalllm/remote_auth`). Order: the
earlier failures first, then the 146 tasks no model has tried (the 23 GPT-5.4 mini solved are never re-run).

Re-run of the 8 failures (7 from the first gpt-oss run, plus GPT-5.4 mini's advanced_29): advanced_1 and advanced_13
**certified**; advanced_10, 11, 12, 23, 24, 29 failed. All 6 failures were then examined. Fixes on our side:

| task | what was ours | fix |
|---|---|---|
| 10, 11 | `ps = []`, `cnt = len(...)` (Lean's `=`) refused as unreadable | `repair._single_eq`: a lone `=` outside `let` is `==` |
| 10 | `forall (p: nat), body` (Lean comma) refused; `forall (x: T) in l:` gave Lean that does not parse | `lspec_syntax.binders(quantifier=True)`; `lean_syntax` drops the type of a bounded binder |
| 23 | `m as nat` refused | `repair._as_nat` |
| 11 | true loop exit unproved (`∀ k < i, P l[k]!` with `i = len`, then majority) | exit tactic: `i = len`, split cases, `forall_mem_iff_idx`, `filter_le_half_or_eq` |
| 12, 23 | false steps reported as "may still be true": the counter-example run only covered a term directly under the loop, and an invariant with an undecidable part (`forall y: ...` over Int) stopped it | `dynamic.loop_finding(conds=...)` runs a step that is one branch of `cases` while the state is in that branch; `decidable_part` runs with the conjuncts that can be computed |
| 23 | true init `exists k: pow(2,k) * n == n` unproved; true exit of a halving loop unproved | init witness 0/1 tactic; `Refine.pow2_mul_odd_int` + halving-loop exit tactic |
| 24 | the `[] ∈ subsequences nums` induction was weakened by `cases` hypotheses on `nums` | induct over a fresh list (`generalize`) |
| 29 | `max(...)` over the spec's subarrays unproved: the spec maps each subarray to its counts first | `Refine.filter_all_count_map_length` + a `max?.get!` max-length tactic |

The rest is the model's: advanced_10's invariants never give `rem = 1` at exit (gold cannot prove 10 either); 11 and
12's other invariants are false (counter-examples now shown); 23's first loop invariant is false for n <= 0.
Every new tactic was checked in Lean on the model's own obligation (probe files) before it went in.

Second re-run (2026-11-16, with the fixes above): advanced_11 **certified** (1 call). advanced_10, 12, 23, 24, 29 failed
again, each for something on our side as well as the model's:

| task | what was ours | fix |
|---|---|---|
| 10 | `let prod = ... in body` (ML style) read `in` as membership: "unexpected end", four times | `repair._let_in` (inner lets first, so nested `let ... in` keep their scopes); the parser now says a `let` needs `;` |
| 12 | `dup == some x` (Lean application) refused; `exists j k: p` refused; the comma repair turned valid `exists j, k: p` into `exists j: k: p` | `repair._some_arg`, `repair._spaced_binders`; `_QUANT_COMMA` leaves name lists alone |
| 23 | true halving-loop exit with the exponent a state variable (`2^i * c == n`, no `exists`) unproved | second halving exit tactic (`obtain ⟨k, hk⟩ : ∃ k, 2^k * m = n := ⟨_, by assumption⟩`) |
| 24 | untyped `let rec inc(l) := match l with | [] => ...`: Lean's "pattern contains metavariables", no hint, same reply three times | the parser takes `let rec inc(l: list[int]): bool = ...` (before only `inc((l: list[int]))`); a hint for that Lean error |
| 29 | true brute-force term (the spec's own enumeration, `if x > acc` max) at the root, no case on `nums = []`, unproved; true `len(nums)` when every count is `<= k`, unproved (eight attempts) | tactics for postconditions `(l = [] ∧ r = 0) ∨ (l ≠ [] ∧ ...)`: split on `l = []` then `maxlen_spec`; and the whole list as the longest subarray |

Every saved reply was re-read with the old and the new text repairs: 5 more now parse, none stopped parsing.

Third re-run (2026-11-16): advanced_29 **certified** (17 calls; the two advanced_29 tactics above). Fixes from the rest:
`forall (p, e) in acc:` crashed the printer (a regression of the bounded-binder change: the tuple pattern sits in the
type slot; fixed, and every saved reply now translates without an internal error); `forall x in f(l), p` and `; in`
repaired; advanced_23's iff-invariant halving exit and bounded search `range(n + 1).any(pow(2, x) == n)` (true, both
unproved) now have tactics, checked in Lean. Remaining model-side: advanced_12's exits lack `count(x) > 1`;
advanced_10's inner exit needs facts about the task's own `removePrimeFactor` (prover limit, like gold).

Fourth pass (2026-11-16): advanced_23 **certified** (bounded-search tactic). Two fixes that concern every task: (1) a
bounded binder over a list with a pattern, `forall (p, e) in acc:` / `forall (pair) in acc:`, was printed
`∀ (p, e) ∈ acc` / `∀ (pair) ∈ acc`, which Lean does not parse (checked); now `∀ _x0 ∈ acc, match _x0 with | (p, e) =>
...` and `∀ pair ∈ acc`. (2) A postcondition's `let rec` helper written by its bare name (`subsequences`) in a step became
a Lean auto-bound implicit, so the step type-checked and could not be proved; `lspec_agent._bare_helpers` now qualifies
them before elaboration (names the step binds itself are left alone). Repairs added: tuple argument kept in `x.m (a, b)`,
curried `let rec f (x: T) (y: U)` and its Lean-style calls, `lambda a b, body`, a missing final `)`, `.0` explained.
Open for advanced_24: the root `max(...)` with Int lengths (`max?.get!` over `↑l.length`) and a bind/term pair differing
only in where the cast sits need Int lemmas (not done).

## 12. Offline fixes after the GPT-5.4 mini re-run (2026-11-23/24, no model calls)

State: Verina L_spec joint 109/131 tried (177 tasks). The 22 unsolved, by cause:

| cause | tasks |
|---|---|
| the hand-written derivation fails too (whole-task proof needed, §8) | advanced_10, basic_27, basic_102, basic_104 |
| solvable once the model writes the step (cheap re-run, ~$0.10) | basic_33, advanced_51 |
| solved on replay of its own saved replies | advanced_52 |
| model-side or a lemma fitted to the task (Kadane 45/75, `head?` of a `flatMap` 79, ...) | the rest |

Fixes (commits 28c0543, 7cb0835, 72f9e48):

| what | fix |
|---|---|
| a loop step that **timed out** got no counter-example search (only "unproved" did); advanced_42's body, false on the first iteration (`minp` starts at 0 and stays 0 on Nat), was reported as "may still be true" | `_run_the_loop` runs for timeouts too |
| an invariant true on every run but too weak to be kept one iteration at a time has no counter-example from a run | `dynamic.inductive_finding`: `plausible` over inputs **and** state (maxSize 8; default sizes missed it), called when a run finds nothing. A state it finds is a counter-example to the obligation itself (sound) |
| results kept 1500 characters of feedback, cutting the counter-example off (the model always got all of it) | 3000 |
| `take(k, l)`, `sortBy` written as library functions (advanced_76: all four root attempts) | hint with the L_spec spelling (`l[:k]`, `sorted(l, lambda a, b: ...)`) |

Replays: the 11 tasks not re-run on 11-23 (`rr1123b`): 0/11; every changed verdict is an intended refusal (a fourth
nested `bind`, a `cases` on a condition already assumed). Gold regression on 5 loop tasks (`gold_ind1124`): 5/5 verified.
`test_lean_core.py` fails ~5 tests on the previous commit too ("unknown tactic": the fixture's small imports).

## 13. Fitted lemmas, timeout fall-through (2026-11-25 to 11-29, no model calls)

**Task-specific lemmas (`lspec_run.py --fitted`, `FormalLLM/lean/fitted.py`).** Owner's decision 2026-11-25 (§8
option 2): lemmas written for single tasks, labelled task-specific, and every count reported **with and without** them.
At task start they are proved by Lean into the helper set; their tactics (gated by a regex on the obligation) are tried
first among the special tactics. Tasks: advanced_10, basic_27, basic_102, basic_104 (the whole-task lemmas of their own
hand-written derivations, `exports/all_derivations.json`), advanced_79 (five lemmas on `head?` of a `flatMap`, `filter`
over `range'`, `zipIdx`/`take`/`drop`).

| | without `--fitted` | with `--fitted` |
|---|---|---|
| Verina strict gold | 173/177 (171 without the two task-specific engine tactics of §10) | 177/177 (fit4: the four whole-task tasks, verified) |
| advanced_79, the model's own step (reordered replay, not a model solve) | unproved | certified, verified |

**Prover fixes (general).**
* `_check`: a cascade **TIMEOUT** now falls through to the special tactics (before, only UNPROVED did). advanced_29's
  shape tactic proves it in 8 s; it had failed since the 11-23 lemma edit made its cache cold.
* Shape tactic for "the maximum of a `flatMap`" (Kadane-like, advanced_45/75): `max?.get!` facts proved inside the
  tactic (`engine.MAX_OF_LIST`), not in `lemmas.py`. Model steps of advanced_45 prove (44–50 s); a synthetic
  advanced_75 step proves (98 s).

**Cache caveat.** Any edit to `lemmas.py` changes `Derivation._context_hash` and makes the whole verdict cache cold;
tasks near the 90 s obligation timeout (advanced_13/28/29/45/46/75) then fail in a batch. Prove new facts inside a
tactic; if the library must change, re-measure gold cold before calling it a regression.

Gold regression for these changes (`fit1125g`): Verina advanced_29/52/73/79, basic_21: 5/5 verified; HumanEval
below_zero, sum_to_n, longest, max_element: 4/4 verified.

Next: the paid re-run of the 22 unsolved Verina tasks with `--fitted` (owner's approval and cap pending).

## 14. Paid GPT-5.4 mini runs, 2026-11-29/30 (L_spec joint)

| run | tasks | solved (file check) | spent | cap |
|---|---|---|---|---|
| `v2fit1129` (`--fitted`) | the 22 unsolved | 4: advanced_45, advanced_76, basic_33, basic_43 | $3.27 | $4 |
| `v2new1130` | the 46 never tried | 40 | $1.33 | $6 |

None of the 44 new solves uses a fitted lemma (the five fitted tasks all failed), so the counts are the same with and
without `--fitted`. **Verina L_spec joint: 153/177 verified, every task tried** (gpt-oss-120b 82, GPT-5.4 mini 71;
mixed because the free gpt-oss run came first). advanced_24 (gpt-oss, certified 11-16) had its file check written into
its row on 11-30: verified, standard axioms, 5/5 tests.

Unsolved (24): advanced_10, 12, 30, 42, 5, 51, 52, 58, 62, 67, 71, 75, 78, 79, 8, 80;
basic_102, 104, 27, 51, 54, 69, 89, 90.

Possible prover gaps (the model's step came back unproved, never false), to check offline:

| task | step |
|---|---|
| basic_51 | binary search: `(mid + 1, high)` when `a[mid] < key`, invariant `a[:low].all(< key)`; needs sortedness |
| basic_54 | whole-solution `min(range(size(a)).flatMap(...))`: the MIN twin of the max-of-flatMap tactic |
| advanced_75 | Kadane loop exit; the max-of-flatMap tactic is gated to `term` steps |
| advanced_51 | merge-loop body `(i + 1, j, acc ++ [a[i]])` under a `pairwise` invariant |
| advanced_79 | (fitted) the model wrote `.find?(lambda p: True)`, not `.head?`; the fitted tactic does not match |

Model-side: advanced_42, basic_89 (a step proved false 10 times, resent unchanged), basic_69 (nested binds), basic_90.
Slow: advanced_78 (5.8 h), advanced_67 (3.6 h), advanced_71 (2.6 h), nearly all Lean time.

Offline fixes after these runs (2026-11-30, no model calls; gold regression `gap1130`, the 7 tasks the new tactics can
fire on: 7/7 verified):

| task | fix | check |
|---|---|---|
| basic_54 | general: `min(L)` of an index enumeration, spec "some element attains it, all are >=" (`List.min?_eq_some_iff`; `L` read from the statement, `engine._arg_before`) | the model's own first reply re-judged (`rp1130`): **solved**, 1 call, file check verified |
| basic_51 | general: a sorted array (`Pairwise (· ≤ ·) a.toList`) with `take`/`drop` `all` facts, in index form (`arr_all_take_iff`, `sorted_arr_le`) and `grind` | the model's binary-search step proves (61 s); its later replies were for another tree, so it needs a re-run |
| advanced_79 | **task-specific** (`fitted.py`): the same proof after `find? (fun _ => true) = head?` | the model's first step of 11-29 proves (56 s) with `--fitted` |

Not fixed: advanced_75 (the exit needs the model's set of sums matched to the spec's, the body Kadane's update);
advanced_51 (the merge step is true; it needs sortedness of both inputs and a permutation argument).

## 15. Other models on the unsolved tasks, 2026-12-01/02 (owner: "max 11 dollar ... total")

| model | tasks reached | solved (file check) | cost | cap |
|---|---|---|---|---|
| Claude Opus via the Claude Code CLI (`--model claude-cli:opus`, `ClaudeCLIProvider`: fresh tool-less session in an empty folder per call; plan usage, API-equivalent cost counted) | 1 of 4 (advanced_42, stopped by the cap) | 0 | $3.06 API-equivalent | $3 |
| GPT-5.4 (`openai:gpt-5.4`, `--fitted`, tag `g54_1201`) | 12 of 24 (stopped on advanced_78 by the cap) | **2: advanced_5 (1 call), advanced_75 (2 calls)** | $7.90 | $7.89 |

**Verina L_spec joint: 155/177 verified** (gpt-oss-120b 82, GPT-5.4 mini 71, GPT-5.4 2); neither new solve uses a
fitted lemma. advanced_75 is GPT-5.4 writing the spec's own enumeration and `max(...)`, proved by the max-of-flatMap
tactic. Not reached by GPT-5.4: advanced_78, 79, 8, 80; basic_102, 104, 27, 51, 54, 69, 89, 90 (resume with the same
tag and a new cap). The Claude run was slowed by another job on the machine (Lean restarts, prompt cache expiring between
calls: $0.37 instead of ~$0.07 per call).

Offline follow-up: advanced_42, GPT-5.4's brute-force `max(ps)` over pairs (and `0` when nothing gains) came back
unproved 10 times, never false: check as a prover gap.

## 16. HumanEval past 150, 2026-12-02/03 (owner: "beat this 150/164 ... put gpt oss to work not gpt 5.4")

All prover/framework work; the only model calls were free gpt-oss-120b runs. The 12 HumanEval tasks left unsolved after
§2 (147/159) were given to gpt-oss first (`oss1202`: 0/12), then each failure was probed offline as in §9.

| task | model whose replies verify | how | fitted? | result file |
|---|---|---|---|---|
| he_090 next_smallest | GPT-5.4 mini (replay of its first-run replies) | new tactic: second smallest of `l.dedup.mergeSort[1]!` | no | `..._rpmini1203_joint.jsonl` |
| he_009 rolling_max | gpt-oss-120b (fresh run `oss009b_1203`, replayed on the current engine) | new tactic: append-one loop step (`acc ++ [x]` under a length + prefix invariant, also with an extra conjunct); `by_cases` + `if_pos/if_neg`, not `split_ifs` | no | `..._rposs009b_1203_joint.jsonl` |
| he_087 get_row | GPT-5.4 mini (replay) | new tactic: the spec orders adjacent entries (`result[k]!`, `result[k + 1]!`) and the result is built from `List.range` (filter/map/reverse, rows by flatMap): the relation holds pairwise by construction, giving the adjacent order and no duplicates | no (was `TAC087`) | `..._rp087g_1204_joint.jsonl` |
| he_020 find_closest_elements | GPT-5.4 mini (replay) | new tactic: argmin/argmax `foldl (fun best p => if k p < k best then p else best) (L.headD d)` for any key `k` (`<`, `≤`, `>`, `≥`), facts proved inside the tactic (no library edit, cache stays warm) | no (was `TAC020_LE/LT`) | `..._rp020g_1204_joint.jsonl` |

**HumanEval L_spec joint: 151/159 verified, with no fitted tactics** (151/164 counting the 5 tasks with no L_spec spec
as failures; Refine4LLM reports 150/164). On 2026-12-03 it was 151 with fitted and 149 without; on 2026-12-04 the two
fitted tactics were replaced by general ones (above), and both tasks verify without `--fitted`. `fitted.py` keeps
`TAC087`/`TAC020_*` for the record; nothing in the count uses them.

- he_009: the gpt-oss run itself was EXHAUSTED (30 calls, 3 h) because it started on an older engine; its step
  `(i + 1, res ++ [numbers[i]])` proves in 50 s on the current one, and the replay of its own replies is SOLVED (6 calls).
- gpt-oss used the bare type `list` once; `dsl/feedback.py` now has a hint for it (`list[int]`).
- Gold regression for the engine changes: `tac1203` (he_009/014/062/090/152, 5/5), `g009_1203` (he_009/014/062/152,
  4/4), `g1204` (every spec with an adjacent-order clause, and he_020): 10/11, the one failure he_087, whose gold
  derivation has failed in every gold run since v3. he_020's gold took 1456 s (295–973 s before, one failure in
  `recheck1123`): borderline on time, as before.
- Still unsolved (8): he_001, he_025, he_059, he_071, he_099, he_111, he_114 (Kadane body, as Verina advanced_75's
  gap), he_129. Strict gold (no fitted tactics) fails all 8 as well.

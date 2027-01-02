# Handoff — state on 2026-12-24

The one current handoff. Read this, then [`Reading Material/29_LSpec_Workflow.md`](Reading%20Material/29_LSpec_Workflow.md)
(how the L_spec workflow works). Standing rules are in [`CLAUDE.md`](CLAUDE.md). Older handoffs (setup history, the
Verina prover log from 2026-11-13 to 12-21, the second-PC runs) are kept in [`docs/history/`](docs/history/).

## 1. The goal

LLM-guided program refinement with Lean as the only judge. The model only chooses laws (`loop`, `cases`, `bind`,
`term`) and writes their parameters in L_spec; **it never writes proofs**. Lean proves every obligation. A task counts
as solved only when its finished Lean file compiles in a fresh process with standard axioms (propext,
Classical.choice, Quot.sound), the dataset's own statement, and all tests true.

## 2. Results (2026-12-24)

| | HumanEval (164) | Verina (177) |
|---|---|---|
| Plain call, GPT-5.4 mini (tests only) | 122 | 147 (too high: prompt showed reference helpers on 39 tasks) |
| Plain call, GPT-5.4 (tests only) | 149 | 158 helpers hidden (fair) / 163 shown |
| Refine4LLM (paper: GPT-4, Coq, own specs) | 150 | – |
| L_spec, GPT-5.4 mini alone, union over runs | 151 (of the 159 it ran on; 147 live + 4 replays) | 151 without task-specific lemmas, 153 with |
| L_spec, ladder, union over runs (mini → GPT-5.4 on failures; Verina also gpt-oss-120b) | 162 (152 live + 10 replays) | **173** |
| L_spec, one framework (F5 = 8e87229), one live pass, 2026-12-29/30 | GPT-5.4 alone **153** (USD 5.54, headline); mini alone **147** (USD 1.81); gpt-4.1 alone **145** (USD 5.78); mini → GPT-5.4 on its 15 failures **156** (USD 3.49) | – |
| Strict gold (our hand-written derivations, no model; measured 2026-12-24) | 162 of 162 (he_087 first passed 2026-12-24) | 177 of 177, no task-specific lemmas |

- **How the 162 was counted:** a union over runs from 2026-11-10 to 12-23 on many prover versions: 152 tasks solved in live
  runs (mini 147, GPT-5.4 5) plus 10 whose saved model replies verified only when replayed on a newer prover (mini: he_009,
  020, 087, 090; GPT-5.4: he_001, 059, 099, 111, 114, 129). Mini's 151 is 147 live + 4 replays. Live solves only, all runs to
  12-29: 160 (he_001 and he_087 have replays only). gpt-4.1's 157 is 153 live solves over F1–F5 plus 4 replays on F6. The Verina
  totals also include replays; that split has not been tallied yet.
- HumanEval out of reach: he_032 (floats), he_039 (spec unsatisfiable).
- Verina left: advanced_58, advanced_62, advanced_67, basic_27. All paid-tried; the model picks a new design each run.
  Do not spend more on them without the owner's go-ahead.
- Plain-call details: [`benchmarks/results/baseline_gpt-5.4.md`](benchmarks/results/baseline_gpt-5.4.md),
  [`baseline_gpt-5.4-mini.md`](benchmarks/results/baseline_gpt-5.4-mini.md).

## 3. Running now and next (owner's order)

1. **Done 2026-12-23:** GPT-5.4 mini on its 38 Verina failures on prover `e572327` (prof key). `mini38_1223`
   (commit c372326, cap USD 1.50 reached after 25 tasks): 8 solved (advanced_4, 13, 49, 53, 55, 57, 72, 75).
   `mini13_1223` (commit 0db6685, the 13 not reached, USD 1.08): 4 solved (basic_2, 24, 51, 69). Mini alone = **151**
   (153 with fitted lemmas); 26 still fail. Mini's advanced_4 program is brute force (copies the 2^n spec).
2. **Done 2026-12-24: efficiency (brute-force) fix** (Prof. Hou, 2026-12-09; must go in the paper, write-up drafted in
   `../TODO_paper.md`). 11 verified Verina programs were 2^n: LIS (advanced_4, 24, 25, 31, 32, 33, 34), LCS (advanced_2,
   3, 27), max subset product (advanced_43); all 11 specs enumerate every subsequence.
   - Prover `80eee65`: `Refine.lisLength`, `Refine.lcs`, `Refine.maxProduct` in `lemmas.py`, each proved against the
     enumeration by induction; `engine.efficient_tactics`; a prompt hint when the spec enumerates; steps whose code
     enumerates are refused (`--allow-exponential` turns it off). Gold trees now efficient
     (`benchmarks/datasets/verina_oracle_af.py`); the old ones are in `exports/verina_bruteforce_derivations_2026-12-23.json`.
   - Strict gold 11/11. Mini re-run `eff11_1224` (commit 24cdd75, prof key, $0.04): **11/11 verified, 1 call each**, every
     program a library call. Verina stays 173.
   - Speed test `benchmarks/lspec_speed.py` (one run on n=60 inside Lean, 5 s limit): all 11 new programs fast (0.02-0.04 s,
     also on a sorted worst case); all 13 earlier verified programs slow (`speed_verina_eff11_{after,before}.jsonl`).
     Plain calls (`speed_verina_eff11_plain2.jsonl`): GPT-5.4 passes tests on 7, all slow; mini passes 9, only
     advanced_34 efficient (it uses the leaked reference helper). `speed_verina_eff11_plain.jsonl` is an earlier, wrong
     build of the plain programs (missing compat prelude and helpers): ignore it.
2b. **No brute force, part 2 (2026-12-25).** Owner: "We dont want to do brute force". `lspec_speed.py --number
   1000000000` (Nat/Int inputs set to 10^9) exposes loops up to the input value; classified every slow program by hand
   (`speed_numtasks_{humaneval,verina}.txt`).
   - Gold trees made efficient (strict gold, no fitted): he_024, 031, 049, 059, 060, 075, 076, 077, 083, 129, 150;
     Verina basic_7, 28, 53, advanced_14, 23. Sources: `benchmarks/datasets/lean_oracle_he_c.py`,
     `verina_oracle_ag.py` (loaded last; `exports/all_derivations.json` matches). Old trees: `probe/fix1225/old_gold_*.json`.
   - Library (`lemmas.py`): `walks`/`lexMinWalk_spec`, `starts_ends_one`, `prime_iff_trial`, `div_minFac_largest`,
     `maxPrimeFactor_spec`, `lastPrimeFactor_eq`, `three_primes_iff`, `powMod_eq`, `cube_search`, `pow_search_int(_le)`,
     `exists_pow_iff_range`. Engine: `closed_form_tactics`, `number_tactics`.
   - Model side: `prompts.SEARCH_FACTS` hint; `lspec_agent.value_search` refuses a step that searches up to an input value
     (also through a variable bound to it). Mini runs eff15/eff9/eff4 (prof key, $0.92 total) plus free replays.
     Efficient verified model programs: he_024, 031, 049, 059 (replay rp_eff4), 075, 076, 083, 129, 150, basic_28,
     advanced_14.
   - 12-26: basic_43 closed form (`Refine.sum_odd_fourth_dvd`, gold `eff1225e`). Strict regression `reg1225` on the
     final prover: 177/177, 162/162, 5/5 (no fitted). Speed with inputs 10^9 + 7 (`*_goldp1227`, `*_minip1227`; plain
     10^9 = 1000^3 hid he_077's search): every changed gold program fast.
   - Still brute force: gold he_147 (n^3), advanced_58 (unsolved); mini he_077, he_060, basic_43 (not re-run),
     basic_53, advanced_23. A small mini re-run on these 5 needs the owner's go.
3. **Done 2026-12-26/27: GPT-4 stand-in** (Refine4LLM used instruct-tuned "GPT-4", no snapshot; the original gpt-4 /
   gpt-4-turbo are not served). Owner chose gpt-4.1 (pinned `gpt-4.1-2025-04-14`), HumanEval only, cap USD 10, prof key.
   `gpt41_humaneval_1226.sh` (prover c8918c2, `--attempts 2 --retractions 1` to save money): 114/162, USD 4.90.
   `gpt41_f48_1226.sh` (default 4 / 3, its 48 failures, cap USD 5.10): cap reached after 30, +9 (he_005, 043, 046,
   056, 061, 076, 094, 102, 103). `eff5_gpt41u18_1227.sh` (the 18 not reached, cap USD 3): +3 (he_115, 130, 151),
   USD 2.34. **Total on framework F1: 126/164, USD 12.35.** Failures: `gpt41_failed_1227.txt` (36).
3b. **In progress 2026-12-27: gpt-4.1 above 150** (owner: "we need gpt 4.1 results more than 150 ... cant say ours is
   best until we beat that"; any framework change means re-running GPT-5.4 on the same framework). Diagnosis of the
   36 failures (offline): term-first steps 77/86 solved, loop-first 16/35, bind-first 9/21; two-`for` comprehensions
   refused 13 times (he_000, he_040 never left goal 1); a counter-example showed only the inputs. Framework F2
   (0180d45, 5d6479d): nested comprehensions, hints (`to_nat` on a nat, `l.join(sep)`), stable-sort fact, a paragraph
   on choosing a step + optional "plan" field in the reply, the step's value at a counter-example. Replay (no calls):
   he_000, he_040 verify. Probe `gpt41_f2probe_1227.sh` (36 failures, USD 3.96): **18/36 solved** (126 + 18 = 144, mixed
   frameworks). Its 18 failures, diagnosed (`lean_probe.py dump --replay-run` on trimmed replies, no calls): gpt-4.1 wrote
   correct library terms that were unproved (`(negs.max?, poss.min?)`, `min` over a nested range, an argmax with a
   tie-break, `if q >= 0 then ⌊q + 1/2⌋₊ else ...`), stepped `range`s, Python tuple order, `None` in one branch, `int`
   loop counters, and rewrote the specification's own helpers by hand. Framework F3 (1e636f0 … ec05f69): stepped
   `range(a, b, s)`, lexicographic tuple comparison, `l[a:a+k]` as `take k`, repairs (`v if c else None` → `some v`,
   an `int` index or variant → `Int.toNat`), a rat→int hint, the prompt names the specification's own functions,
   library `Refine.opt_max_cases`/`opt_min_cases`, shape tactics for an `Option` extremum, a comprehension's
   `min?/max?.get!`, the argmax-with-least, and a `term` `if c then a else b` that is not proved is retried as
   `cases c` with the two values (all general, no task lemmas). On replay gpt-4.1's own replies for he_136, he_114,
   he_099 now verify, he_158's obligation is proved. `gpt41_f3full_1228.sh` (all 162, cf3a915): **139/162** on
   this one framework, USD 6.03, 6 new (union 150). F4 (441ebab): translator slips named (`len` with two arguments,
   `all()` of a condition), `Refine.find_reverse_range'_cases`, reverse-find and bounded-any search tactics;
   `gpt41_f4fail_1228.sh` (12 never-solved, USD 1.44): +he_118 (151). F5 (8e87229): `forall k: cond: body`, a stray
   comma before `for`, the int-index repair for bound variables, bounded-any with the binder's own bound
   (`List.take_take`); `gpt41_f5fail_1229.sh` (11 never-solved, USD 1.57): +he_087, he_111. **gpt-4.1 alone: 153/162
   (= 153/164), USD 25.35 over all runs**, union of verified solves (only failures re-run); best single run 139 (F3).
   Still failing: he_001, 009 (append-step prover gap), 020, 038, 071, 083, 099, 132 (proved on an earlier reply,
   probe/f5; the run's reply needs a position-specific finisher, probe/f6, not adopted), 135.
   Diagnosis of the rest (12-29, saved replies): he_001 invariants never strong enough for the exit (model); he_020
   sorts and takes the closest adjacent pair, which needs a general "sorted list: min adjacent gap <= any pair gap" plus
   "sorted positions map to distinct input positions" lemma pair (gold uses an O(n^2) double loop instead; candidate
   prover work); he_099 rounds with `floor_nat` (clamps negatives to 0), so the q < 0 branches are false (model); one
   true leaf (q >= 0, q - floor < 1/2) is unproved, a floor-bound shape gap, but fixing it alone would not solve it.
   **Done (2026-12-30; started 12-29 with `chain_f5_1229.sh`, all on 8e87229):** strict gold HumanEval **162/162** (done 06:31,
   `run_humaneval_gold_reg1229_joint.jsonl`); ladder done 23:29: **mini alone 147/162** (USD 1.81, tag mf5_1229), GPT-5.4
   on its 15 failures 9 solved (USD 1.68, g54f5_1229), **mini -> GPT-5.4 156/162 in one pass** (USD 3.49). Left: he_001, 068,
   076, 087, 118, and he_086 (GPT-5.4's `String.mk w.toList.mergeSort` passed the step check but the certificate failed,
   `Expected type must not contain metavariables`: a step-check/certify mismatch to fix). → `ladder_f5_1229.sh` (mini on
   all, cap USD 3; GPT-5.4 on mini's failures, cap USD 6) → strict gold classic and Verina. Deck:
   `presentation/LSpec_results_2026-12-30.pptx` (`build_deck_1230.js`).
   Classic gold on F5: 5/5. Verina gold stopped after 30 tasks to put gpt-4.1 first. Then (2026-12-30, owner asked)
   `gpt41_f5full_1230.sh`: gpt-4.1 on all 162 HumanEval tasks on F5, one fresh pass: **145/162**, USD 5.78 (tag
   gpt41f5full_1230). Failed: 001, 009, 019, 020, 038, 046, 056, 071, 083, 087, 090, 099, 111, 114, 132, 135, 155 (8 of them
   solved in earlier runs: 019, 046, 056, 087, 090, 111, 114, 155); no new solves, union stays 153. Mini and gpt-4.1 share 139
   solves; 9 tasks beat both. Strict gold Verina on F5: **177/177** (done 2026-12-30 09:18,
   `run_verina_gold_reg1229_joint.jsonl`). Second F5 pass on gpt-4.1's 17 failures (`pass2_f5_1230.sh`, owner approved): +2 (he_056, 111), **147/162 over two
   passes**, union still 153; mini's second pass is paused (cap USD 1, rerun the script on F5 to resume).
   **F6 = 42acf9c (2026-12-31):** general tactics for running maximum/minimum lists, the closest pair of a sorted list, fixed-size string
   chunks and substring search. gpt-4.1's saved answers for he_009, 020, 038, 132 now verify (`replay_f6b_1231.sh` and the f6gpt41f5full
   replay, no model calls): **gpt-4.1 157/162** = 153 live + 4 replays. Its one-pass F5 score stays 145. Strict gold regression on F6:
   `gold_reg_f6_1231.sh` (started 2026-12-31, resumes by tag; logs `log_gold_f6_<dataset>_1231.txt`).
   **done 2027-01-01: HumanEval 162/162, Verina 177/177, classic 5/5** (he_103 was cut off by the laptop sleeping; its re-run is
   `f6he103_1231`). One fresh pass each of gpt-4.1 and GPT-5.4 on F6: `onepass_f6_0101.py` (cap USD 9 per model, started 2027-01-01).
   **gpt-4.1: 143/162** (USD 5.09; F5 pass 145): + he_009, 020, 046, 132; − he_050, 068, 077, 103, 136, 158. The PC was short of memory:
   the same solves took a median 2.0x the F5 pass's time, and the limits are wall-clock; 8 tasks ended "out of time" (001, 019, 050, 068,
   087, 099, 103, 111). he_019's first try ran while the PC was in and out of standby and was replaced by a second (also failed).
   Own solves over all runs stay 157, now 156 live + 1 replay (he_038). GPT-5.4's pass is paused (rerun the script to resume).
   **Paper headline (owner, 2026-12-31): GPT-5.4's own 153** (one pass, F5), not the 162 ladder union. Compare like with like:
   one pass 153 / gpt-4.1 145; own solves over all runs 156 (154 live + 2 replays) / gpt-4.1 157 (153 live + 4 replays).
   **GPT-5.4 alone on F5, one pass over all 162 (2026-12-31, `g54_f5full_1230.sh`, owner approved): 153/162**, USD 5.54:
   144 of 147 (tag g54f5rest_1230) + 9 of the 15 it ran on 12-29 (g54f5_1229). Failed: 001, 068, 075, 076, 086, 087, 114,
   118, 158; mini solved 075, 114 and 158 on F5, so mini's solves cannot be counted as GPT-5.4's. he_050 was cut off by a
   network drop and run again (`..._network_cut.jsonl.txt`). Next (owner): general prover fixes for gpt-4.1's correct
   steps: he_132, he_038, he_009, he_020.
4. **Strict-gold regression** after the prover change of 80eee65 — done 2026-12-24. Full runs `reg1224` (prover 6cff63a):
   Verina 172/177, HumanEval 160/162. New failures basic_34, basic_38, he_079: their proofs had come from
   `exact?`/`grind +suggestions` search or slow unfolding, which the larger library pushed past the time limits. Fixed
   with shape tactics (filter-prefix loop exit; `Refine.allsame_exit`; binary digits `Nat.toDigits 2` abstracted after
   the library facts), each under a second. Checks: `shape1224` 16/16 (every gold tree with the first two shapes),
   `bin1224` 3/3 (he_079, he_084, he_103). Now Verina 174 strict (basic_102/104/27 need `--fitted`), HumanEval 161
   (he_087's gold derivation has never passed strictly, in any run since v3; it counts through a model's replay). The
   docs' earlier "strict gold 162" was never one strict run. Then he_087: gold writes `(filter …).reverse.map`, the
   ordered-list tactic read only `(… .map …).reverse`; one more case (`g087_1224` SOLVED, first strict pass ever;
   `adj1224` 9/9 on the other adjacent-order specs). **HumanEval strict gold 162/162.** Classic (`reg1224`): 3/5,
   fast_power and sqrt_approx fail (no earlier classic strict run is recorded; not a headline set).
   Then the three fitted-only Verina tasks, each from its derivation's own lemma made general and moved to the library:
   `Refine.ts_outer_exit` (two-sum outer exit, basic_102), `first_rep_none`/`first_rep_some` (first repeated element
   by `find?` over the indices, basic_27), `filter_append_alist_spec` (map update as a filter, fed to the existing
   map-update tactic, basic_104); `fit3_1224` 3/3 strict. **Verina strict gold 177/177, no task-specific lemmas.**
   `fitted.py` still lists them (harmless); model-run counts are unchanged by this.
   Classic: two arithmetic shape tactics (a halving loop step from `k % 2 = 1` / `¬ (k % 2 = 1)`, k written as 2q+1 or
   2q, then `linear_combination` with the invariant; the variant `⌊A / d⌋₊ + 1 - k` decreasing via `Nat.le_floor` and
   `(X - 1/2)^2 ≥ 0` from the guard `X * X ≤ N`): `cls1224` + `cls1224b` **classic 5/5**; `half1224` 10/10 on every gold
   tree with a parity hypothesis and `/ 2`. **Strict gold is now full on all three sets: 162 + 177 + 5.**
   Free replay (`replay4_1224.sh`, prover 2822b2d, no --fitted) of the latest saved replies for the 4 Verina tasks no
   model has solved (GPT-5.4 g54_1218 and fx1220d, mini mini38/mini13): 0 solved. Their failures are model designs
   (advanced_58: checks x+6, x+7, ... one by one; advanced_62: nested let rec, once unparseable; basic_27: a scan whose
   steps do not hold), not missing derivations: our own derivations of all 4 prove.

Other open items: the owner's own key (`../.api`) returns HTTP 401; 465
certificates were committed by accident (untracking them was asked, no answer yet).

## 4. Rules for runs (from the owner)

- **Escalation ladder:** every task first goes to the cheaper model; only its failures go to a stronger one. Never run
  full sets with a stronger model.
- **Never re-run solved tasks:** solved once = solved for that configuration.
- **Fix, then infer:** for a failed task, fix the prover gap first (check with a free replay of the saved replies),
  then run the model on that task alone.
- Report counts with and without task-specific (`--fitted`) lemmas. Narrow shape-keyed tactics in the engine count as
  general.
- Baselines are run once, fairly, and never tuned.
- Paid runs: only after the owner approves, with `--max-usd <cap> --paid-ok`. Keys are read only as
  `export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus)` (prof key, GPT-5.4 and now mini) or `../.api` (own key);
  never print, copy or commit them. Grep logs for `sk-` before committing.

## 5. Where things are

| what | where |
|---|---|
| Lean engine (laws, obligations, tactic cascade, shape tactics, certificate) | `FormalLLM/lean/engine.py`, `laws.py`, `session.py` |
| proved library lemmas (`Refine.*`; `NAMES` near the end) | `FormalLLM/lean/lemmas.py` |
| task-specific lemmas (only with `--fitted`) | `FormalLLM/lean/fitted.py` |
| counter-example search (small values, then a wide pass) | `FormalLLM/lean/smallscope.py`, `dynamic.py` |
| L_spec ↔ Lean translator | `FormalLLM/dsl/lspec_syntax.py`, `lean_syntax.py`, `steps.py`, `defs.py`, `ops.py` |
| feedback, hints, prompts, library facts, examples | `FormalLLM/dsl/feedback.py`, `prompts.py`, `cheatsheet.py`, `examples.py` |
| the model loop | `FormalLLM/lean/lspec_agent.py` |
| runner (whole tasks) | `benchmarks/lspec_run.py` |
| translation checks | `benchmarks/lspec_steps.py`, `lspec_equiv.py`, `lspec_specs.py` |
| fresh-process verifier | `benchmarks/verify_derivations.py` |
| hand-written derivations (gold) | `exports/all_derivations.json` (humaneval 162, classic 5, verina 177) |
| task exports (description, spec, derivation per task) | `exports/` |
| results | `benchmarks/results/lspec/` (`run_*.jsonl`, `log_*.txt`, `verified/*.lean`) |
| plain-call baselines | `benchmarks/lean_baseline.py`, `benchmarks/results/{humaneval,verina}/` |
| results deck | `../presentation/` (outside the repo; `build_deck_1223.js`) |

## 6. Common commands

```bash
# model run (paid: needs the cap), one configuration at a time
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag <tag> --max-usd <cap> --paid-ok --task-timeout 1800 --only <tasks>
# free re-check of saved replies on the current prover
python benchmarks/lspec_run.py --dataset verina --model replay-run:<run.jsonl> --workflow joint --only <tasks>
# strict gold (prover check, no model)
python benchmarks/lspec_run.py --dataset humaneval --model gold --attempts 1 --retractions 0 --only <tasks>
# translator check (all counts must stay full), first without Lean
python benchmarks/lspec_steps.py --dataset humaneval --no-lean
# unit tests (run files, not the whole suite)
python -m pytest -q FormalLLM/tests/test_lspec.py
```

## 7. Setting up a new machine

```bash
git clone -b main https://github.com/prakrititz/Research.git Symbolic_LLM_new
```
`-b main` matters: the GitHub default branch is `o3run`.

Versions: **Lean 4.34.1, Mathlib tag `v4.34.1`**, REPL `leanprover-community/repl` (commit `193cf4b`) with its
`lean-toolchain` set to `leanprover/lean4:v4.34.1`.

```bash
# 1. elan into ~/.formalllm/elan
export ELAN_HOME=~/.formalllm/elan
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
export PATH=$ELAN_HOME/bin:$PATH
# 2. a Lake project requiring Mathlib v4.34.1 in ~/.formalllm/lean-env-parent/lean-env
mkdir -p ~/.formalllm/lean-env-parent && cd ~/.formalllm/lean-env-parent
lake +leanprover/lean4:v4.34.1 new lean-env math
cd lean-env && echo 'leanprover/lean4:v4.34.1' > lean-toolchain
#   in lakefile.toml, the mathlib [[require]] must have:  rev = "v4.34.1"
lake update && lake exe cache get
# 3. the REPL in ~/.formalllm/repl
cd ~/.formalllm && git clone https://github.com/leanprover-community/repl && cd repl
git checkout 193cf4b && echo 'leanprover/lean4:v4.34.1' > lean-toolchain && lake build
# 4. Python 3.10+ packages
python -m pip install lark z3-solver pytest evalplus certifi
```

Other locations: `FORMALLLM_ELAN_HOME`, `FORMALLLM_LEAN_PROJECT`, `FORMALLLM_LEAN_REPL`. Knobs: `FORMALLLM_LEAN_IMPORTS`
(default `import Mathlib`), `FORMALLLM_LEAN_MAX_GB` (restart the REPL above this, default 6),
`FORMALLLM_LEAN_STANDBY=0` (no warm standby REPL; use on machines with little RAM).

Check the setup in this order: `pytest -q FormalLLM/tests/test_lspec.py`, `lspec_steps.py --dataset humaneval
--no-lean`, then `lspec_run.py --dataset humaneval --model gold --only he_002_truncate_number --attempts 1
--retractions 0` (SOLVED verified=True).

## 8. Pitfalls already hit

- One Lean-heavy job at a time (each REPL holds 4–6 GB with Mathlib).
- Any edit to `lemmas.py` invalidates the verdict cache; near-timeout gold tasks can then fail once.
- `lemmas.py` and `engine.py` are CRLF on disk; git stores LF (the warnings are harmless).
- Windows: pass `C:/...` paths to Python, not `/c/...`; read JSON files in Python (PowerShell piping adds a BOM).
- `GoldModel` answers the same step every time: use `--attempts 1 --retractions 0` for gold runs.
- The shared test fixture imports only part of Mathlib; tests that build a `Derivation` need `FULL_IMPORTS`.

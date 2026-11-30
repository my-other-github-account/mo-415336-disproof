# A counterexample to Wolff’s Corollary 2.9(ii)

Complete Lean refutation of the statement proposed in [PR 153860](https://github.com/lefttosolve2/open-math-agents/pull/153860) by unbowedgod. Source: [Jxt921, MathOverflow 415336](https://mathoverflow.net/questions/415336), on Harvey Wolff’s *V-cat and V-graph*. Ansi Bai’s answer gives the cyclic inversion construction with C4. This Lean implementation uses C3. No claim of mathematical priority.

Use a one-object Set-enriched category with endomorphisms C3 and addition as composition. Take the identity and negation functors, with the identity as the required section. The homwise coequalizer distinguishes zero from nonzero: a map equalizing negation takes the same value at 1 and 2 and hence factors uniquely. Any functor with that projection would give the same image to 1+1 and 2+1, which is impossible.

Checked with Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. From a matching Mathlib workspace, run `lake env bash /absolute/path/to/replay.sh`. The imported upstream statement contains its original placeholder; `#print axioms OMA.disproof` reports only `propext`, `Classical.choice`, `Quot.sound`. Local verification is not hosted acceptance. Code: Apache-2.0; see LICENSE and upstream NOTICE.

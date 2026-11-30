# Three Second-Row Multiplications in AK(3)

**Hiromu Yasuno** · Partial result on the Andrews–Curtis moves for AK(3)

[English paper (PDF, 2 pages)](verification/ak3_e3_return/submission_en.pdf) · [LaTeX source](verification/ak3_e3_return/submission_en.tex) · [Submission text](verification/ak3_e3_return/submission_en.txt) · [Download the English edition](https://github.com/kushuel-pixel/ak3-three-return-four-conditions/releases/tag/rev2-en) · [日本語](README_ja.md)

When can a pair $(w,b_4)$ return to $E_3=(f,b_4)$ using exactly three right multiplications on the second word? Theorem 1 gives four necessary and sufficient conditions on two intermediate words. Theorem 2 determines which words of the form $x^n y$ pass the last condition. Height and the number of moves on the first word are unrestricted.

## Claims and evidence

| Claim | Where to check it |
| --- | --- |
| **Theorem 1.** Write $M_a(s,t)$ when the image of $s$ in the quotient by the normal closure of $a$ is conjugate to the image of $t$ or its inverse. Put $b=b_4$. A return with exactly three second-row right multiplications exists iff some $u,v$ satisfy $M_b(w,u)$, $M_u(b,v)$, $M_v(u,b)$ and $M_b(v,f)$. | [Lean equivalence](verification/ak3_e3_return/SecondMixQuestion.lean#L87) |
| **Theorem 2.** For every integer $n$, the terminal condition $M_b(x^n y,f)$ holds exactly when $n=2^k$ for some nonnegative integer $k$. The extension to a primitive final word uses Nielsen’s rank-two primitivity theorem. | [Lean classification](verification/ak3_e3_return/TerminalPowers.lean#L202) · [Cordes et al., Theorem 1, p. 1927](https://doi.org/10.1093/imrn/rnv370) |
| **Height 44.** For the 72 starting pairs in §4, every witness has at least one intermediate word of cyclically reduced length 17 or more. | [Starting-word enumeration](verification/ak3_e3_return/check_first_conjugacy.py) · [Outer tables](verification/ak3_e3_return/check_intermediates.py) · [Lean exclusion and length bound](verification/ak3_e3_return/ShortCentral.lean#L144) |

For the length bound, Python checks coverage of the two outer tables through length 16. They contain 64 first and 363 last intermediate words. Lean verifies the exclusion of all 5,861 pairs satisfying the exponent-sum constraint. The two coverage hypotheses appear as `left` and `right` in the [audited theorem statement](verification/ak3_e3_return/audit/axioms.log). Whether any of the 72 pairs admits such a return, whether 17 is attained, and whether $S$ reaches $E_3$ remain open.

## Relation to earlier submissions

- **ACC-P000029** separates $S$ and $E_3$ when the height is capped at 28. **ACC-P000034** gives a 44-move path from the official scoring start to $S$. The present criterion begins at $(w,b_4)$ and imposes no height cap. [Cap-28 result](https://github.com/kushuel-pixel/ak3-connection-013/blob/906baa95d8a76691b0f2b828e49aedd6b5fbb621/submission018/EXIT_AND_RENAMING.md) · [44-move path](https://github.com/kushuel-pixel/ak3-scored399-submission/blob/52a3ab75fdc9a35edd794ad485db2240ba9dcc15/AK3_SUBMISSION_2026-11-27_rev2/02_SUBMISSION_en.md)
- **ACC-P000039** and **ACC-P000040** count right multiplications on both rows along paths from $S$ to a different fixed endpoint $(a,b)$. Here the counted moves act on the second row and the endpoint is $E_3$. [Six-alternating-or-eight result](https://competition.sair.foundation/contributor-network/acc/ACC-P000039) · [Lower bound of eight](https://competition.sair.foundation/contributor-network/acc/ACC-P000040)

## Reproduce the checks

From the repository root or the extracted source ZIP, use Bash, Python 3 and Lean 4.35.0 via elan and Lake. The first run needs network access for the pinned dependencies and their precompiled cache.

```sh
lake exe cache get
lake build
lake env bash verification/ak3_e3_return/check.sh
```

The last command checks 39 Lean modules, runs three Python checks and prints the axiom audit. The two main theorems and the conditional length bound use `propext`, `Classical.choice` and `Quot.sound`. The archived kernel and Python run predates the Japanese rev2 manuscript. The audit was recorded for rev2. During GitHub packaging the full rev2 run reproduced their combined output byte for byte. [Kernel and Python output](verification/ak3_e3_return/audit/kernel-suite.log) · [Axiom audit](verification/ak3_e3_return/audit/axioms.log) · [Base build log](verification/ak3_e3_return/audit/lake-build.log)

To typeset the English paper, run `tectonic verification/ak3_e3_return/submission_en.tex` from the repository root. The English text is an AI-assisted translation of the [Japanese manuscript](verification/ak3_e3_return/submission_ja.pdf). The English edition uses the proofs, scripts, certificates and logs from [Japanese rev2](https://github.com/kushuel-pixel/ak3-three-return-four-conditions/releases/tag/rev2), based on the [upstream verification project](https://github.com/kushuel-pixel/vesta-lean-verification/tree/bb58423f80d79896a883850958e8381d0e086277).

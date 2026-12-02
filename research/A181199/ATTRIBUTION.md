# Attribution

| Contribution | Credit |
| --- | --- |
| Sequence and counting problem | [OEIS A181199](https://oeis.org/A181199). The imported Left to Solve statement credits Sudharsan Rajendiran. |
| Third-order recurrence | Christoph Koutschan. See [Kauers and Koutschan, section 6.4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.html). |
| Mathematical proof and symbolic certificate for the five-row recurrence | [minimumnz's published argument and certificate](https://github.com/minimumnz/open-math-agents/tree/8299a4ce2eceff23d134fffb9f5b73c3cd73bf38/research/five-row-tableaux). |
| Three-row identity and mixed-height reduction | The [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/127996) credits Sun for the three-row identity and Toolbloxindex for isolating the mixed-height identity. |
| Lean verification in this directory | Prepared by Kanash1i with OpenAI Codex assistance. It formalizes the tableau counts, integral identities, matching classification, path recurrence, rational arithmetic certificates and the transport to the published statement and both hypotheses. |

The original statement and reduction headers are preserved in [OMAStatements](OMAStatements) and [OMAReductions](OMAReductions). The [license](LICENSE) and [upstream notice](NOTICE) accompany them. The [final audit](final-axioms.txt) lists the transitive axioms for all four theorems.

[SHA256SUMS](SHA256SUMS) covers each other file in this directory. Run `shasum -a 256 -c SHA256SUMS` from this directory to check the source snapshot. The [README](README.md) gives the pinned Lean and mathlib versions and the command to compile the proofs.

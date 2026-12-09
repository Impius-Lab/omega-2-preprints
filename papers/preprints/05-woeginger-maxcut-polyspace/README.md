# Paper 5 — Polynomial-Space Exact Max-Cut in $`O^*(1.9716^n)`$ Time via Multi-Tip $`k`$-Clique

**Author:** Houssem Aguentil (Impius-Lab, Algiers, Algeria — `2aghous94@gmail.com`)
**Classification:** MSC 2020 `68Q25`, `68W40`, `05C85` (`cs.DS`)

## Summary

Resolving Woeginger's Open Problem `4.7(b)` (2008) for unweighted and polynomially weighted instances, this paper sharpens the blockwise factored evaluation of Jabal Ameli, Mohrin, and Nederlof (`arXiv:2611.24750`) and generalizes their decomposition to multi-tip tuples $`k = 2m + p + r`$ ($`m \ge 2`$ matched pairs, $`p \ge 1`$ left tips, $`r \ge 1`$ right tips):

- At $`k = 8`$ ($`m = 3, p = r = 1, q = 676`$), counting $`8`$-cliques takes $`O(N^{7.913655})`$ time and $`O(\log N)`$ space, solving unweighted and $`\mathrm{poly}(n)`$-weighted `Max-Cut`, `Max-DiCut`, `#Max-Cut`, and `#Max-2-SAT` in $`O^*(1.985094^n)`$ time and $`O(n)`$ space (strictly below $`1.99^n`$).
- Scaling $`p = \alpha m`$ and $`r = \beta m`$ jointly as $`k \to \infty`$ converges to a unique global integer optimum at $`q^* = 422`$, achieving $`O^*(1.971524^n)`$ time and $`O(n)`$ space for sufficiently large constant $`k`$.
- Proves exact $`k = 5`$ algebraic cancellation obstructions ($`m = 1`$, $`S_3`$, and $`\mathbb{Z}_3`$) and shows that the $`\mathbb{Z}_2`$ decomposition strictly dominates prime $`\mathbb{Z}_3`$ ($`1.973696^n`$) and $`\mathbb{Z}_5`$ ($`1.979513^n`$) cyclic shifts.

## Files

- `main.tex` & `references.bib` — self-contained `amsart` manuscript source.
- `woeginger_maxcut_polyspace.pdf` — compiled PDF (`Tectonic 0.17.0`).
- `arxiv_paper5.tar.gz` — clean arXiv submission source tarball (`main.tex`, `main.bbl`, `references.bib`).
- `verify_paper5.py` — standalone zero-dependency Python 3.12+ verifier (`Decimal(135)` outward Fenchel duality, global $`q^* = 422`$ branch-and-bound, exact integer multilinear identities across `56/56` subsets + `9/9` $`\mathbb{Z}_3`$ choices).

## Verification

```bash
python3 verify_paper5.py
python3 verify_paper5.py --selftest
```

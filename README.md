# Erdős 939 · JSP-000780

For each integer r ≥ 4, does there exist a set of exactly r − 2 distinct positive r-full integers with collective gcd one whose sum is also r-full? Here r-full means that each prime divisor occurs to exponent at least r.

The answer to the universal question is **no**. The obstruction occurs at r = 4. The required sets exist for every r ≥ 5.

* [Original.lean](Original.lean) states the negative answer directly with finite sets, gcd, prime factors and powers. Its second theorem excludes all positive coprime fourth-full pairs with fourth-full sum, without an ordering hypothesis.
* [Statement780.lean](Statement780.lean) gives the classification and the consequences for pairs in the terminology of the conjecture.
* [Exclusion780.lean](Exclusion780.lean) joins the finite certificates to the analytic estimates and proves the obstruction.

## Reproduction

Use Lean 4.34.1, Git, Python 3.9 or later and the pinned Mathlib revision in [lake-manifest.json](lake-manifest.json). From the root of the checkout on Linux or macOS, run

```sh
lake exe cache get
lake env python3 verify.py --smoke
lake env python3 verify.py
```

The optional smoke test checks four modules including a small batch of actual pairs. Only the final command checks the theorem. It reads [sources.json](sources.json), verifies source hashes, checks the pinned dependency revisions and builds each project module into a new directory under `replay/`. It runs one Lean process at a time with `-j1`. No GPU, compiler plugin, external table generator or uploaded proof object is required. The full run is computationally intensive. Budget hours on a personal computer.

After a local interruption, `lake env python3 verify.py --resume NAME` continues from the named directory under `replay/`. Use only a directory you created yourself. The script checks recorded digests of the sources, dependencies, outputs and logs. Running without `--resume` always starts fresh. The printed RSS is the largest individual child process's resident memory, excluding downloads. Total system memory usage can differ.

For the eight statements in the two entry files, the script checks that each transitive axiom report is contained in `propext`, `Classical.choice` and `Quot.sound`. The default Lake target is also `Original`. Lake can schedule independent files concurrently. Use the sequential script above to bound parallelism.

## Proof outline

1. [Reduction](Reduction.lean) relates the two-element case to ordered coprime triples. [Classification780](Classification780.lean) uses the known constructions in the positive cases.
2. [Height780](Height780.lean) specializes OpenAI's formal height estimate, giving the strict bound 2⁷⁴. [Global74](Global74.lean) exposes the global inequality to the weighted bounds in this development. [Bridge780](Bridge780.lean) translates the prime factor predicate to valuations. The proof does not require the sharper numerical cutoff from the paper.
3. [Reduce74](Reduce74.lean) rules out even sums and the odd square pair case. For the remaining triples the even addend is divisible by 16, so the odd addend and sum agree modulo 16. [Rows74](Rows74.lean) and [Labels74](Labels74.lean) prove coverage by fourteen residue and type combinations. Both orders of the addends are checked. [Direct74](Direct74.lean) proves these cases suffice.
4. [Batch](Batch.lean) and the residue 15 modules use finite partitions. For larger cases, [Bridges](Bridges.lean) permits two orders to share the same calculation. [L0Ready](L0Ready.lean) proves coverage of the common even-addend masks below 2⁷³. [LargeTail](LargeTail.lean) handles the remaining high interval in the fourth-power sum case.
5. [Sound](Sound.lean) proves that any true hit survives the modular tests and reaches the relevant leaf of the search tree. Collisions can leave extra candidates. The final test on natural numbers has a proof that every genuine fourth-full difference passes. [Pieces](Pieces.lean) and [Stream74](Stream74.lean) connect the checked pieces to the original enumerations. The packed lists, hexadecimal literals and bitmaps are inputs to checked propositions. No correctness assumption about their preparation is a premise.
6. Finite computations are checked in the Lean kernel. The mathematical note's quantitative counting extension is outside the scope of these entry theorems. The earlier version used native evaluation for the finite step. This version replaces it with kernel proofs.

[NOTICE.md](NOTICE.md) records the mathematical and formal sources. The mathematical exclusion is due to OpenAI. The problem-specific formal reduction, weighted refinements and finite certificates here use the upstream formal estimates.

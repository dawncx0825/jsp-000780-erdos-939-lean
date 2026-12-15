# Erdős 939 · JSP-000780

The question asks for a set of exactly r − 2 distinct positive r-full integers with collective gcd one and r-full sum, for **every** r ≥ 4. The obstruction is r = 4.

[Original.lean](Original.lean) spells out the negative answer as `Original939.main_negative` using only Finset and Nat operations. The companion theorem `Original939.no_sum` excludes all positive coprime fourth-full pairs with fourth-full sum, including the case of equal summands. [Statement780.lean](Statement780.lean) gives the equivalent answer using the definitions of the conjecture and the classification `Erdos939.existenceClassification`. For r ≥ 4 the required set exists exactly when r ≥ 5.

## Reproduce

Use the pinned Lean 4.34.1 toolchain, Git and the Mathlib revision in the manifest. On Linux or macOS with Python 3, the following commands use the Mathlib cache and perform a **sequential** source build of the proof. No GPU or cluster is required. The expensive part is the last computation in Finite74.

```sh
lake exe cache get
lake env python3 verify.py --smoke
lake env python3 verify.py
```

The quick test checks the enumerator and decision procedure at 2⁴², counts the 9,325 generated entries and exercises deliberately small test lists. It does not verify the full result. The last command rebuilds every proof dependency in this repository into a fresh directory under `replay/`. It runs one Lean process at a time with `-j1`, prints CPU and elapsed time per module and reports the largest child process RSS. This measurement excludes dependency downloads and is not a system-wide memory measurement.

A conventional Lake build is also configured. Lake may build independent modules concurrently. For a low-memory machine use the sequential command above. The command `lake build +Smoke` tests the small example only.

## Proof and trust

1. [Height780.lean](Height780.lean) specializes the spectral and local estimates from OpenAI/math to a bound strictly below 2⁷⁴. The proof uses the intermediate Lean bound, which is weaker than the bound in the paper.
2. [Generate780.lean](Generate780.lean) proves coverage by numbers of the form x⁴ y⁵ z⁶ w⁷. [Bridge780.lean](Bridge780.lean) connects prime factors to the valuation condition and reduces the obstruction to the finite range.
3. [Fast780.lean](Fast780.lean) compares odd terms in compatible residue classes modulo 16. An even term is either a difference or a sum. The test checks the filter and exact dictionary on every even entry before scanning pairs. The filter uses low words, while the exact lookup and gcd use natural numbers. [Sound780.lean](Sound780.lean) proves that success of this Boolean test rules out every possible counterexample.
4. [Finite74.lean](Finite74.lean) uses Lean's `native_decide` to evaluate that test at 2⁷⁴. The compiler, native toolchain and runtime are additional trust dependencies. The generated native library comes solely from Lean's translation of Fast780. No hand-written native arithmetic or external search results supply premises. The final files print their transitive axiom dependencies.
5. [Reduction.lean](Reduction.lean) connects the two-element set at r = 4 to an ordered coprime pair. [Classification780.lean](Classification780.lean) uses the known positive cases. The quantitative counting extension in the [mathematical note](https://github.com/dawncx0825/jsp-000780-erdos-939-paper/blob/eef414229d7b18d6bebe1fe521825c262bcf2c0d/Erdos-939.pdf) is outside these Lean statements.

See [NOTICE.md](NOTICE.md) for the mathematical and formal sources. This repository uses the published exclusion as mathematical background and supplies a formal reduction and a separate finite calculation.

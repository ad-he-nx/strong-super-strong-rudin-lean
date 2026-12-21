# Strong and super-strong Rudin on two ranges and a finite criterion

Adam Henriksson

For $N\ge6$, the strong form of Rudin’s conjecture asks whether the progression $1+24j$, $0\le j<N$, contains as many squares as any arithmetic progression of $N$ integers with nonzero step. The super-strong form identifies every maximizer when the last term of the reference progression is a square and $N\ge8$.

This repository gives the comparison and equality cases on two ranges of lengths, further results for individual steps, and an exact finite criterion for the two assertions at all lengths. The six [statements](RudinChallenge.lean) and [proofs](RudinSolution.lean) use the Lean development accompanying the [research note](https://zenodo.org/records/25350812).

## The result

Write $Q(N;q,a)$ for the number of squares among $a,a+q,\ldots,a+(N-1)q$ and $K(N)=Q(N;24,1)$. The start $a$ is an integer and the step $q$ is a positive integer. Reversal deals with negative steps. Zero counts as a square. A **jump** is a length $N$ at which $24N-23$ is a square.

| Declaration in `RudinPalomar` | Statement |
| --- | --- |
| `strong_ranges` | $Q(N;q,a)\le K(N)$ for $6\le N\le157$ and for $N\ge17{,}877$. The reference attains the bound. |
| `superStrong_ranges` | At jumps with $8\le N\le156$ or $N\ge18{,}096$, equality holds exactly when $(q,a)=(24b^2,b^2)$ for a positive integer $b$. |
| `unique_ranges` | At these jumps, a squarefree $\gcd(a,q)$ leaves the unique pair $(24,1)$. |
| `moderate_step` | At every $N\ge6$ the comparison holds for each step satisfying any of the three bounds below. At a jump with $N\ge8$ the same bounds give the equality criterion. |
| `window_suffices` | A specified exclusion for 21 square positions implies both assertions at all lengths. The exclusion is an explicit hypothesis. |
| `finite_criterion` | The two unrestricted assertions together are equivalent to the absence of a particular tie at two consecutive jumps. The theorem proves both directions of this equivalence. |

The three alternative bounds on a step are

- at most 17 distinct prime divisors,
- $q<469153525437627883933080$, or
- $q\le16(N-1)^{10}$.

At length eight the reference has five squares at indices $0,1,2,5,7$. The progression starting at $-23$ with step 24 misses the last of these squares. At length nine it ties the reference. This explains the restriction to jumps in the equality statement.

## From spans to a finite test

Let $H_m$ be the index of the $m$-th square in $1+24j$, starting with $H_1=0$. Strong Rudin controls how tightly square positions can be packed. Uniqueness requires keeping the endpoint in the test for a rival of span at most $H_m$. At twenty hits this produces an additional case, with ninth and tenth positive offsets 67 and 78.

The proof compresses the progression to coprime parameters and uses parity, bounds for five square terms, and the signs of square roots modulo prime powers. Inclusive searches handle up to 21 hits. Estimates for the common difference rule out rivals with at least 220 hits. For the remaining 22 through 219 hits there are two useful formulations.

1. **A sufficient condition.** `WindowExclusion` rules out a primitive progression with 21 square indices $0=z_0<\cdots<z_{20}$ satisfying $z_i\le90i$. The exact step and starting-value bounds are in [the challenge](RudinChallenge.lean). This is the hypothesis used by [`Rudin.Span.window_only`](Rudin/SpanTwentyOne.lean).
2. **An equivalence.** Put $J(n)=H_{n+1}+1$. A failure would give $21\le n<219$ and a primitive pair $(s,b^2)$ such that $Q(J(n);s,b^2)=Q(J(n+1);s,b^2)=n+1$. Here $24\mid s$, $469153525437627883933080\le s<10^{954}$, $s$ has at least 18 distinct prime divisors, $0<4b<s$ and $\gcd(s,b^2)=1$. At the first jump this progression ties the reference. At the second it has gained no further square. Conversely, the equality criterion at the first jump alone rules out such a primitive tie, since $s>24$. This gives `NoPlateau ↔ Strong ∧ SuperStrong`.

The finite criterion can be very large. Neither reduction asserts that the finite computation has been discharged.

## Development

- **[v1 · 17 December 2026](https://zenodo.org/records/25316930)** — Initial reduction to a sharp bound on the span of square positions.
- **[v2 · 17 December 2026](https://zenodo.org/records/25350812)** — Lean development and research note *Strong and super-strong Rudin via a sharp span bound*. The note (`Rudin-span.pdf` in `Rudin-Lean.zip`) replaces the conditional height argument and describes the formal results, the test at consecutive jumps and the remaining external computation in §§7–11.
- **[v3 · 18 December 2026](https://zenodo.org/records/25376544)** — *The Strong and Super-Strong Forms of Rudin’s Conjecture*. A weighted estimate gives the stricter bound $z_i<73i$ for $i>0$. The paper presents the unrestricted argument and describes its computational verification in §§7–9.

The v3 preprint reports 443 arithmetic evaluations and one search evaluation by `native_decide`. Those evaluations rely on the compiler and runtime. The six comparisons here use the v2 proof sources and keep the remaining arithmetic explicit. The [Comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. No external search output enters the proofs.

## Earlier work

[González-Jiménez and Xarles](https://doi.org/10.1112/S1461157013000259) established the small cases through length 52. [Alexey Kravatskiy](https://github.com/alexlegeartis/RudinConjecture/tree/b9c7abe0cf099a56d608d5e65d6387a52e834277/strong) developed the sign, quartet and search arguments. [Evan Sinclair Smith](https://github.com/evnsnclr/rudin-strong-palomar/tree/77dfc92971b0f27c2cb73943a06252f36877703b) formalized the comparison on two ranges and the large-step reduction. The [discussion of the step bounds](https://github.com/alexlegeartis/RudinConjecture/issues/1) explains how the two arguments fit together. The inclusive proof adapts Smith’s estimates and treats ties at the endpoint.

[Source notes](THIRD_PARTY.md) give the revisions and licences, including the work of Vincent Koc, OpenAI, the Formal Conjectures authors and the PaperLib contributors. The preprint credits GPT-6.3 Astra as the principal AI contributor to the proof. OpenAI Codex (GPT-6) assisted with the port, the six comparison statements and proofs, the checks and documentation.

## Reproduction

The repository includes the Lean sources for the six statements and their local dependencies. Use [elan](https://github.com/leanprover/elan), Git, Python 3.11 or later and the committed Lake manifest. The project pins Lean 4.35.0 and [Mathlib `56a0058`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The archived v2 project uses Lean 4.34.1. The [port record](provenance/sources.tsv) identifies the change for each imported file. The signed-count and residue interfaces in [RudinABC](RudinABC) use Mathlib and the Pivot proofs.

```sh
python3 scripts/check-lean-sources.py
python3 scripts/check-project.py
export LEAN_NUM_THREADS=1
lake exe cache get
lake build RudinChallenge RudinSolution
python3 scripts/check-axioms.py
```

The [Lake configuration](lakefile.toml) builds the 2,477 local dependencies of `RudinSolution` in batches of at most six modules. Each batch waits for the preceding batch through Lake’s `needs` field. The `-j1` option gives each compiler one Lean worker. These settings apply to a plain `lake build RudinSolution`, including the build in Palomar’s verifier. The optional `LEAN_NUM_THREADS=1` setting above further limits Lake on smaller machines. Mathlib, kernel replay and the independent checkers have their own resource requirements.

The build order is generated from the local imports. After changing those imports, run `python3 scripts/build_batches.py --write` and then `python3 scripts/check-project.py`. The latter checks that every local dependency appears in the expected batch. An early change can cause later batches to rebuild.

The certificate files are expensive to recheck. Allow several hours on a machine with limited parallelism. The six proof holes in `RudinChallenge.lean` specify the questions for Comparator. [Audit.lean](Audit.lean) imports only the solution.

For the comparison, use a Linux host with Bubblewrap and support for unprivileged user namespaces.

```sh
bash scripts/verify-comparator.sh
```

The [workflow](.github/workflows/preflight.yml) checks the source inventory and runs [Palomar’s full mechanical preflight](https://github.com/PalomarRegistry/PalomarSubmission/blob/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92/.github/workflows/submission.yml) on each push to `main` or manual dispatch. The report identifies the exact commit checked. The [v2 archive](https://zenodo.org/records/25350812) supplies the original standalone replay scripts, bitmap and research note for the separate computational checks. These are unnecessary for building this repository.

## Licence

Original material is available under [CC BY 4.0](LICENSE). Third-party work retains its own terms and attribution. See [THIRD_PARTY.md](THIRD_PARTY.md) and [formalization.yaml](formalization.yaml).

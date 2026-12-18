# Lean proofs for "Reducible Markov modulation, pole order, and tail behavior in random growth models"

[![Lean](https://github.com/alexisakira/reducible-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/alexisakira/reducible-lean/actions/workflows/lean.yml)

Machine-checked proofs, in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4), of the matrix-analytic results in

* Brendan K. Beare and Alexis Akira Toda, "[Reducible Markov modulation, pole order, and tail behavior
  in random growth models](https://doi.org/10.1017/jpr.2026.10105)", *Journal of Applied Probability* (2026).

Sections 2 and 3 of the paper (Proposition 2.1, Lemmas 2.2–2.4, 3.2, 3.3, Theorem 3.1 and
Rothblum's index theorem, Theorem 3.4) are formalized. Section 4 (applications to Markov
additive processes) is not; see below.

`PaperResults.lean` lists every formalized result, in paper order, with the Lean
theorems that prove it, and checks that none uses `sorry` (a missing proof) or an axiom beyond
the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). CI runs this
check on every push. `ROADMAP.md` lists the status of every result and the modeling choices.

## What Lean checks, and what it does not

Lean checks that each proof is correct, given the Lean statement. It cannot check that the
Lean statement says the same thing as the paper. To make this comparison easy, every
assumption is spelled out in the Lean files, with comments that follow the paper's notation.

## Folder structure

| Path | Content |
|---|---|
| `Reducible/Basic.lean` | Metzler matrices, spectral abscissa `ζ`, access, classes, chains of classes and their length, poles and removable singularities |
| `Reducible/Graph.lean` | Access relation: reflexive-transitive closure, transpose, invariance under the zero pattern |
| `Reducible/PerronFrobenius.lean` | Positive left eigenvector of a nonnegative irreducible matrix (Collatz–Wielandt) |
| `Reducible/Metzler.lean` | Lemma 2.2 (Perron–Frobenius for irreducible Metzler matrices); Lemma 3.2 for irreducible blocks |
| `Reducible/SimplePole.lean` | Lemma 2.4 (Keldysh), simple-eigenvalue case, via Sherman–Morrison |
| `Reducible/SpecAbsDeriv.lean` | Derivative of the Perron root, `ζ'(α) = yᵀA'(α)x / yᵀx` (replaces Lemma 2.3) |
| `Reducible/Irreducible.lean` | Proposition 2.1 |
| `Reducible/Classes.lean` | Block triangular form by classes, spectrum = union of spectra of diagonal blocks, basic classes |
| `Reducible/Chains.lean` | Longest chains of classes starting from a given class |
| `Reducible/Core.lean` | Row-block recursion for `A⁻¹` (replaces Lemma 3.3) and the induction at the heart of Theorem 3.1 |
| `Reducible/Blocks.lean` | Proposition 2.1 and Lemma 3.2 applied to the diagonal blocks |
| `Reducible/Main.lean` | Theorem 3.1 |
| `Reducible/Rothblum.lean` | Theorem 3.4 (Rothblum), as a corollary of Theorem 3.1 |
| `ROADMAP.md` | Status of every result, and modeling choices |
| `LICENSE` | Apache License 2.0 |
| `PaperResults.lean` | Lists each result, in paper order, with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |
| `CITATION.cff` | How to cite (GitHub's "Cite this repository" button) |
| `LICENSE` | Apache License 2.0 |

## How to build

Build outside any synced folder (Dropbox, OneDrive): the build folder `.lake` grows to
several GB, mostly the precompiled Mathlib.

**Windows (PowerShell).**

```
# 1. Git (skip if `git --version` works)
winget install --id Git.Git -e

# 2. Lean version manager elan (skip if `elan --version` works); open a new PowerShell window afterwards
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 3. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/reducible-lean reducible
cd C:\lean\reducible
lake exe cache get
lake build

# 4. Check every result, in paper order
lake env lean PaperResults.lean
```

**macOS and Linux.**

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
# then, in a new terminal:
git clone https://github.com/alexisakira/reducible-lean
cd reducible-lean
lake exe cache get
lake build
lake env lean PaperResults.lean
```

elan reads the file `lean-toolchain` and installs the right Lean version (v4.35.0) itself.
Without `lake exe cache get`, `lake build` compiles all of Mathlib, which takes hours.

The last command prints one line per result, for example

```
OK  lem:PF (Lemma 2.2, Perron–Frobenius for Metzler matrices): perron_frobenius
```

A missing proof or a nonstandard axiom gives an error instead.

## Dependencies

* Mathlib (tag v4.35.0).

## Not formalized here

Section 4 (stopped Markov additive processes and Markov additive processes with reset, with
all its lemmas, theorems and examples) is not formalized. It rests on the
Graham–Vaaler–Nakagawa Tauberian theorem, Nussbaum's lemma on the spectral
abscissa of Metzler matrix functions, and the theory of Markov additive processes, none of which
is in Mathlib.

## Citation

If you use these proofs, please cite the paper. GitHub's "Cite this repository" button
(from `CITATION.cff`) gives the reference in BibTeX and APA.

## License

Apache License 2.0; see [LICENSE](LICENSE). Copyright 2026 Alexis Akira Toda.

# Lean proofs for "Reducible Markov modulation, pole order, and tail behavior in random growth models"

Machine-checked proofs (Lean 4 + Mathlib) of the matrix-analytic results in

* Beare and Toda, "[Reducible Markov modulation, pole order, and tail behavior in random growth models](https://doi.org/10.1017/jpr.2026.10105)", *Journal of Applied Probability*.

Sections 2 and 3 of the paper (Proposition 2.1, Lemmas 2.2–2.4, 3.2, 3.3, Theorem 3.1 and
Rothblum's index theorem, Theorem 3.4) are formalized. Section 4 (applications to Markov
additive processes) is not; see below and `ROADMAP.md`.

## Folder structure

| File | Content |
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
| `PaperResults.lean` | Lists each result with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |

## How to build (Windows)

Clone the repository (https://github.com/alexisakira/reducible-lean) into a folder outside
Dropbox, for example `C:\lean\reducible`: the build folder `.lake\` is several GB. In PowerShell:

```
# 1. Lean version manager elan (skip if `elan --version` works)
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 2. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/reducible-lean reducible
cd C:\lean\reducible
lake exe cache get
lake build

# 3. Check every result, in paper order
lake env lean PaperResults.lean
```

## Dependencies

* Mathlib (tag v4.35.0).

## Not formalized here

Section 4 (stopped Markov additive processes and Markov additive processes with reset, with
all its lemmas, theorems and examples) is not formalized. It rests on the
Graham–Vaaler–Nakagawa Tauberian theorem, Nussbaum's lemma on the spectral
abscissa of Metzler matrix functions, and the theory of Markov additive processes, none of which
is in Mathlib.

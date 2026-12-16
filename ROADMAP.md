# Roadmap

Lean 4 (v4.35.0) + Mathlib (v4.35.0). "Done" means proved with no `sorry`, and
`PaperResults.lean` shows only the standard axioms.

## Status

| Result | Lean | Status |
|---|---|---|
| Lemma 2.2 (Perron–Frobenius, Metzler) | `perron_frobenius` | Done (positive left and right eigenvectors for `ζ`, `ζ ∈ σ(B)`, `Re μ ≤ ζ`) |
| Lemma 2.3 (Ortega, continuity of eigenvectors) | `hasDerivAt_specAbs` | Replaced: the proof only needs that `ζ(A(s))` is differentiable at `α` with derivative `yᵀA'(α)x / yᵀx`, proved directly by a compactness argument |
| Lemma 2.4 (Keldysh) | `tendsto_smul_inv_of_simple` | Done for a simple eigenvalue (the case used), via the Sherman–Morrison formula |
| Proposition 2.1 | `proposition_2_1` | Done |
| Lemma 3.2 | `inv_neg_of_specAbs_neg` | Done for irreducible matrices (the case used in the proof of Theorem 3.1) |
| Lemma 3.3 (block triangular inverse) | `inv_apply_eq_sum` | Replaced by the row-block recursion `(A⁻¹)_{γ,·} = A_{γγ}⁻¹(1_{γ,·} − Σ_{δ≻γ} A_{γδ}(A⁻¹)_{δ,·})`, with induction on the number of classes accessible from `γ` |
| Theorem 3.1 (a), (b), (c) | `theorem_3_1` | Done |
| Theorem 3.4 (Rothblum) | `rothblum` | Done (corollary of Theorem 3.1 with `A(z) = B − zI`) |
| Graham–Vaaler–Nakagawa Tauberian theorem | none | Not formalized |
| Section 4 (all results) | none | Not formalized |

## Modeling choices to confirm

1. **Holomorphy.** `A : ℂ → Matrix n n ℂ` with each entry `DifferentiableOn ℂ` on an open
   set `Ω`. Connectedness of `Ω` and nonsingularity of `A(z)` somewhere are not assumed:
   the conclusion is local at `α`, and nonsingularity near `α` is proved.
2. **Poles as limits.** `IsPoleOfOrder f a d` means `d ≥ 1` and `(z − a)^d f(z)` has a nonzero
   limit as `z → a`, `z ≠ a`; `HasRemovableSingAt f a` means `f(z)` has a limit. For
   meromorphic `f` these are the usual notions.
3. **Irreducibility only at `α`** in Proposition 2.1 (the paper assumes it for all real `s`
   near `α`). Likewise, the hypotheses of Theorem 3.1 on classes refer to the classes of `A(α)`.
4. **One-sided derivatives.** "A nonzero left- or right-derivative" is `HasDerivWithinAt` on
   `Ici α` or `Iic α`. Proposition 2.1 also shows that the two-sided derivative exists.
5. **Chains** are lists of vertices `[i₁, …, i_ℓ]` with `i_k` accessing `i_{k+1}` and not
   conversely; their length is the number of basic classes. The length of the longest chain
   is a `sSup` over such lists, and is attained.
6. **Metzler** for complex matrices: all entries real and off-diagonal entries nonnegative.

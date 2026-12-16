import Mathlib

/-!
# Basic definitions

Terminology of Sections 2 and 3.1 of Beare and Toda, "The effect of reducible Markov
modulation on tail probabilities in models of random growth" (J. Appl. Probab., 2026).

* `IsMetzler M`: the complex matrix `M` has real entries and nonnegative off-diagonal entries.
* `specAbs M`: the spectral abscissa `ζ(M)`, the largest real part of an eigenvalue of `M`.
* `Edge M i j`, `Access M i j`, `Comm M i j`: the directed graph `G(M)` (an edge `i → j` for
  `i ≠ j` with `M i j ≠ 0`), access (`i = j` or a path from `i` to `j`), and communication.
* `IsIrreducible M`: every vertex has access to every vertex.
* `classSet M i`: the class of `M` containing `i`; `classBlock M i` is the principal submatrix
  `M_{γ,γ}` on that class.
* `IsBasic M i`: the class of `i` is basic, `ζ(M_{γ,γ}) = ζ(M)`.
* `IsChain M l`: the list of vertices `l = [i₁, …, i_ℓ]` represents the chain of classes
  `(γ_{i₁}, …, γ_{i_ℓ})`, that is, `γ_{i_k} ≺ γ_{i_{k+1}}` for each `k`.
* `chainLength M l`: the number of basic classes in the chain.
* `maxChainLength M`: the length of the longest chain of classes.
* `IsPoleOfOrder f a d`, `HasRemovableSingAt f a`: `a` is a pole of order `d` of `f`, or a
  removable singularity, stated as limits (for meromorphic `f` these agree with the usual
  notions; see `isPoleOfOrder_iff_meromorphicOrderAt`).
-/

open Matrix Finset Filter Topology

namespace Reducible

section Defs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex matrix is *Metzler* if all its entries are real and its off-diagonal entries are
nonnegative. -/
def IsMetzler (M : Matrix n n ℂ) : Prop :=
  (∀ i j, (M i j).im = 0) ∧ ∀ i j, i ≠ j → 0 ≤ (M i j).re

/-- The *spectral abscissa* `ζ(M)`: the maximum of the real parts of the eigenvalues of `M`. -/
noncomputable def specAbs (M : Matrix n n ℂ) : ℝ := sSup (Complex.re '' spectrum ℂ M)

end Defs

section Graph

variable {n R : Type*} [Zero R]

/-- The directed edges of the graph `G(M)`: pairs `(i, j)` with `i ≠ j` and `M i j ≠ 0`. -/
def Edge (M : Matrix n n R) (i j : n) : Prop := i ≠ j ∧ M i j ≠ 0

/-- Vertex `i` has *access* to vertex `j`: `i = j` or there is a path of edges from `i` to `j`. -/
def Access (M : Matrix n n R) : n → n → Prop := Relation.ReflTransGen (Edge M)

/-- Vertices `i` and `j` *communicate*. -/
def Comm (M : Matrix n n R) (i j : n) : Prop := Access M i j ∧ Access M j i

/-- `M` is *irreducible*: every vertex has access to every vertex. -/
def IsIrreducible (M : Matrix n n R) : Prop := ∀ i j, Access M i j

/-- The class of `M` containing `i`. -/
def classSet (M : Matrix n n R) (i : n) : Set n := {j | Comm M i j}

/-- The class of `i` strictly precedes the class of `j` (`γ_i ≺ γ_j`). -/
def StrictAccess (M : Matrix n n R) (i j : n) : Prop := Access M i j ∧ ¬Access M j i

/-- The principal submatrix `M_{γ,γ}` on the class `γ` of `i`. -/
def classBlock (M : Matrix n n R) (i : n) : Matrix (classSet M i) (classSet M i) R :=
  M.submatrix Subtype.val Subtype.val

/-- A list of vertices `[i₁, …, i_ℓ]` represents a *chain of classes*
`(γ_{i₁}, …, γ_{i_ℓ})`: `γ_{i_k} ≺ γ_{i_{k+1}}` for each `k`. -/
def IsChain (M : Matrix n n R) (l : List n) : Prop := l.IsChain (StrictAccess M)

end Graph

section Chains

open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The class of `i` is *basic*: `ζ(M_{γ,γ}) = ζ(M)`. -/
def IsBasic (M : Matrix n n ℂ) (i : n) : Prop := specAbs (classBlock M i) = specAbs M

/-- The *length* of a chain: the number of basic classes it contains. -/
noncomputable def chainLength (M : Matrix n n ℂ) (l : List n) : ℕ := l.countP (IsBasic M ·)

/-- The length of the longest chain of classes of `M`. -/
noncomputable def maxChainLength (M : Matrix n n ℂ) : ℕ :=
  sSup {d | ∃ l, IsChain M l ∧ chainLength M l = d}

/-- The chain `l` starts in a class containing a vertex `m` with `v m > 0` and ends in a class
containing a vertex `k` with `w k > 0`. -/
def ChainHits (M : Matrix n n ℂ) (v w : n → ℝ) (l : List n) : Prop :=
  ∃ h : l ≠ [], (∃ m, Comm M (l.head h) m ∧ 0 < v m) ∧ (∃ k, Comm M (l.getLast h) k ∧ 0 < w k)

/-- The length of the longest chain `l` with `ChainHits M v w l`. -/
noncomputable def maxChainLengthHits (M : Matrix n n ℂ) (v w : n → ℝ) : ℕ :=
  sSup {d | ∃ l, IsChain M l ∧ ChainHits M v w l ∧ chainLength M l = d}

end Chains

section Poles

variable {X : Type*} [TopologicalSpace X] [Zero X] [SMul ℂ X]

/-- `a` is a *pole of order* `d ≥ 1` of `f`: `(z - a)^d f(z)` has a nonzero limit as `z → a`. -/
def IsPoleOfOrder (f : ℂ → X) (a : ℂ) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ L : X, L ≠ 0 ∧ Tendsto (fun z => (z - a) ^ d • f z) (𝓝[≠] a) (𝓝 L)

/-- `a` is a *removable singularity* of `f`: `f(z)` has a limit as `z → a`. -/
def HasRemovableSingAt (f : ℂ → X) (a : ℂ) : Prop := ∃ L : X, Tendsto f (𝓝[≠] a) (𝓝 L)

end Poles

end Reducible

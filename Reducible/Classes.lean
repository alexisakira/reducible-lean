import Reducible.Irreducible

/-!
# Classes and the block triangular form

Ordering the classes of `M` compatibly with access puts `M` in block upper triangular form
(equation (3.1) of the paper). We do not permute: `classKey M` maps each vertex to a key in a
linear order, equal for vertices of the same class and increasing along edges between classes, and
Mathlib's `Matrix.BlockTriangular` gives the determinant as a product over classes.

* `det_eq_zero_iff_classBlock`: if `N` is block triangular for the classes of `M`, then
  `det N = 0` iff `det N_{γ,γ} = 0` for some class `γ` of `M`.
* `mem_spectrum_iff_classBlock`: the spectrum of `M` is the union of the spectra of the diagonal
  blocks `M_{γ,γ}`.
* `specAbs_classBlock_le`, `exists_isBasic`: `ζ(M) = max_γ ζ(M_{γ,γ})`; there is a basic class.
-/

open Set Filter Matrix Finset Topology

set_option linter.unusedSectionVars false

namespace Reducible

open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The principal submatrix on a set of indices. -/
def blockOf {R : Type*} (N : Matrix n n R) (S : Set n) : Matrix S S R :=
  N.submatrix Subtype.val Subtype.val

lemma classBlock_eq_blockOf {R : Type*} [Zero R] (M : Matrix n n R) (i : n) :
    classBlock M i = blockOf M (classSet M i) := rfl

section Key

variable {R : Type*} [Zero R] (M : Matrix n n R)

/-- The number of vertices with access to `i`. -/
noncomputable def ancCount (i : n) : ℕ := (univ.filter fun k => Access M k i).card

lemma classSet_finset_nonempty (i : n) : (univ.filter (Comm M i)).Nonempty :=
  ⟨i, mem_filter.2 ⟨mem_univ i, Comm.refl M i⟩⟩

/-- The smallest index (under `Fintype.equivFin`) of a vertex in the class of `i`. -/
noncomputable def classMin (i : n) : ℕ :=
  ((univ.filter (Comm M i)).image fun k => (Fintype.equivFin n k : ℕ)).min'
    ((classSet_finset_nonempty M i).image _)

/-- A key for the class of `i`, increasing along edges between classes. -/
noncomputable def classKey (i : n) : Lex (ℕ × ℕ) := toLex (ancCount M i, classMin M i)

variable {M}

lemma ancCount_eq_of_comm {i j : n} (h : Comm M i j) : ancCount M i = ancCount M j := by
  unfold ancCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hk => hk.trans h.1, fun hk => hk.trans h.2⟩

lemma classMin_eq_of_comm {i j : n} (h : Comm M i j) : classMin M i = classMin M j := by
  have : univ.filter (Comm M i) = univ.filter (Comm M j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩
  unfold classMin
  simp only [this]

lemma classKey_eq_iff {i j : n} : classKey M i = classKey M j ↔ Comm M i j := by
  constructor
  · intro h
    simp only [classKey, toLex_inj, Prod.mk.injEq] at h
    obtain ⟨k, hk, hki⟩ := mem_image.1 (min'_mem _
      ((classSet_finset_nonempty M i).image fun k => (Fintype.equivFin n k : ℕ)))
    have hk' : (Fintype.equivFin n k : ℕ) ∈
        (univ.filter (Comm M j)).image fun k => (Fintype.equivFin n k : ℕ) := by
      rw [hki]; have := h.2; unfold classMin at this; rw [this]; exact min'_mem _ _
    obtain ⟨k', hk'1, hk'2⟩ := mem_image.1 hk'
    have : k' = k := (Fintype.equivFin n).injective (Fin.ext hk'2)
    subst this
    exact (mem_filter.1 hk).2.trans (mem_filter.1 hk'1).2.symm
  · intro h
    unfold classKey
    rw [ancCount_eq_of_comm h, classMin_eq_of_comm h]

lemma ancCount_lt {i j : n} (h : Access M i j) (hji : ¬Access M j i) :
    ancCount M i < ancCount M j := by
  unfold ancCount
  refine card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h
  · have : j ∈ univ.filter fun k => Access M k i :=
      hsub (mem_filter.2 ⟨mem_univ j, Access.refl M j⟩)
    exact hji (mem_filter.1 this).2

lemma classKey_le_of_access {i j : n} (h : Access M i j) : classKey M i ≤ classKey M j := by
  by_cases hji : Access M j i
  · exact (classKey_eq_iff.2 ⟨h, hji⟩).le
  · exact Prod.Lex.lt_iff.2 (Or.inl (ancCount_lt h hji)) |>.le

/-- `M` is block triangular for its classes. -/
lemma blockTriangular_classKey : BlockTriangular M (classKey M) := by
  intro i j hij
  by_contra h
  by_cases hi : i = j
  · subst hi; exact lt_irrefl _ hij
  · exact (classKey_le_of_access (Access.of_ne hi h)).not_gt hij

end Key

/-- The diagonal block `toSquareBlock` for the key of `i` is the block on the class of `i`. -/
lemma det_toSquareBlock_classKey {R : Type*} [Zero R] [CommRing R] (M : Matrix n n R)
    (N : Matrix n n R) (i : n) :
    (N.toSquareBlock (classKey M) (classKey M i)).det = (blockOf N (classSet M i)).det := by
  let e : classSet M i ≃ {a // classKey M a = classKey M i} :=
    { toFun := fun a => ⟨a.1, classKey_eq_iff.2 (a.2 : Comm M i a.1).symm⟩
      invFun := fun a => ⟨a.1, (classKey_eq_iff.1 a.2).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← det_submatrix_equiv_self e]
  rfl

/-- If `N` is block triangular for the classes of `M`, then `det N = 0` iff the determinant of
one of its diagonal blocks is zero. -/
lemma det_eq_zero_iff_classBlock {R : Type*} [CommRing R] [IsDomain R] {M : Matrix n n R}
    {N : Matrix n n R} (hN : BlockTriangular N (classKey M)) :
    N.det = 0 ↔ ∃ i, (blockOf N (classSet M i)).det = 0 := by
  rw [hN.det, prod_eq_zero_iff]
  constructor
  · rintro ⟨k, hk, h0⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hk
    exact ⟨i, by rwa [← det_toSquareBlock_classKey]⟩
  · rintro ⟨i, h0⟩
    exact ⟨classKey M i, mem_image_of_mem _ (mem_univ i), by rwa [det_toSquareBlock_classKey]⟩

lemma mem_spectrum_iff_det {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ (μ • 1 - M).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]

lemma blockOf_smul_one_sub (M : Matrix n n ℂ) (S : Set n) (μ : ℂ) :
    blockOf (μ • 1 - M) S = μ • 1 - blockOf M S := by
  ext a b
  simp [blockOf, Matrix.one_apply, Subtype.ext_iff]

/-- The spectrum of `M` is the union of the spectra of the blocks `M_{γ,γ}`. -/
lemma mem_spectrum_iff_classBlock (M : Matrix n n ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ ∃ i, μ ∈ spectrum ℂ (classBlock M i) := by
  have hN : BlockTriangular (μ • 1 - M) (classKey M) := by
    intro a b hab
    have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    simp [hne, blockTriangular_classKey hab]
  rw [mem_spectrum_iff_det, det_eq_zero_iff_classBlock hN]
  simp only [classBlock_eq_blockOf, mem_spectrum_iff_det, blockOf_smul_one_sub]

section SpecAbs

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma spectrum_nonempty [Nonempty m] (M : Matrix m m ℂ) : (spectrum ℂ M).Nonempty := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (charpoly_monic M)),
      charpoly_natDegree_eq_dim]
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨μ, mem_spectrum_of_isRoot_charpoly hμ⟩

lemma re_le_specAbs (M : Matrix m m ℂ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) : μ.re ≤ specAbs M :=
  le_csSup ((M.finite_spectrum.image _).bddAbove) (mem_image_of_mem _ hμ)

lemma exists_re_eq_specAbs [Nonempty m] (M : Matrix m m ℂ) :
    ∃ μ ∈ spectrum ℂ M, μ.re = specAbs M := by
  have := ((spectrum_nonempty M).image Complex.re).csSup_mem (M.finite_spectrum.image _)
  obtain ⟨μ, hμ, h⟩ := this
  exact ⟨μ, hμ, h⟩

end SpecAbs

instance (M : Matrix n n ℂ) (i : n) : Nonempty (classSet M i) := ⟨⟨i, Comm.refl M i⟩⟩

/-- `ζ(M_{γ,γ}) ≤ ζ(M)` for every class `γ`. -/
lemma specAbs_classBlock_le (M : Matrix n n ℂ) (i : n) :
    specAbs (classBlock M i) ≤ specAbs M := by
  obtain ⟨μ, hμ, h⟩ := exists_re_eq_specAbs (classBlock M i)
  rw [← h]
  exact re_le_specAbs M ((mem_spectrum_iff_classBlock M μ).2 ⟨i, hμ⟩)

/-- Every matrix (with at least one row) has a basic class. -/
lemma exists_isBasic [Nonempty n] (M : Matrix n n ℂ) : ∃ i, IsBasic M i := by
  obtain ⟨μ, hμ, h⟩ := exists_re_eq_specAbs M
  obtain ⟨i, hi⟩ := (mem_spectrum_iff_classBlock M μ).1 hμ
  refine ⟨i, le_antisymm (specAbs_classBlock_le M i) ?_⟩
  rw [← h]
  exact re_le_specAbs _ hi

end Reducible

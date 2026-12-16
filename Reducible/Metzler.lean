import Reducible.PerronFrobenius

/-!
# Irreducible Metzler matrices

* `perron_frobenius`: Lemma 2.2 (Perron–Frobenius) for irreducible Metzler matrices: `ζ(B)` is an
  eigenvalue with positive left and right eigenvectors, and bounds the real part of every
  eigenvalue.
* `eq_zero_of_access`: zeros of a nonnegative vector `w` with `(B w)_i ≤ 0` wherever `w_i = 0`
  propagate along the graph of `B`.
* `eq_smul_of_mulVec_eq_zero`: the null space of an irreducible Metzler matrix with a positive
  null vector `x` is spanned by `x`.
* `inv_neg_of_specAbs_neg`: Lemma 3.2 for irreducible matrices: if `ζ(B) < 0` then `B⁻¹ ≪ 0`.
-/

open Set Filter Matrix Finset

set_option linter.unusedSectionVars false

namespace Reducible

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real matrix is Metzler if its off-diagonal entries are nonnegative. -/
def IsMetzlerR (B : Matrix n n ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ B i j

lemma isMetzler_map_iff {B : Matrix n n ℝ} : IsMetzler (B.map Complex.ofReal) ↔ IsMetzlerR B := by
  simp [IsMetzler, IsMetzlerR]

/-- If `r` is the real part of an eigenvalue and bounds the real part of every eigenvalue, then
`ζ(M) = r`. -/
lemma specAbs_eq_of {M : Matrix n n ℂ} {r : ℝ} (hmem : (r : ℂ) ∈ spectrum ℂ M)
    (hle : ∀ μ ∈ spectrum ℂ M, μ.re ≤ r) : specAbs M = r := by
  apply le_antisymm
  · exact csSup_le ⟨_, mem_image_of_mem _ hmem⟩ (by rintro _ ⟨μ, hμ, rfl⟩; exact hle μ hμ)
  · have := le_csSup ⟨r, by rintro _ ⟨μ, hμ, rfl⟩; exact hle μ hμ⟩ (mem_image_of_mem _ hmem)
    rw [Complex.ofReal_re] at this
    exact this

/-- **Perron–Frobenius theorem** for irreducible Metzler matrices (Lemma 2.2). -/
theorem perron_frobenius [Nonempty n] {B : Matrix n n ℝ} (hB : IsMetzlerR B)
    (hirr : IsIrreducible B) :
    (∃ x : n → ℝ, (∀ i, 0 < x i) ∧ B *ᵥ x = specAbs (B.map Complex.ofReal) • x) ∧
    (∃ y : n → ℝ, (∀ i, 0 < y i) ∧ y ᵥ* B = specAbs (B.map Complex.ofReal) • y) ∧
    (∀ μ ∈ spectrum ℂ (B.map Complex.ofReal), μ.re ≤ specAbs (B.map Complex.ofReal)) ∧
    ((specAbs (B.map Complex.ofReal) : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal)) := by
  set c : ℝ := ∑ i, |B i i| with hc
  set B' : Matrix n n ℝ := B + c • 1 with hB'
  have hB'0 : ∀ i j, 0 ≤ B' i j := fun i j => by
    by_cases hij : i = j
    · subst hij
      have : |B i i| ≤ c := single_le_sum (f := fun k => |B k k|) (fun k _ => abs_nonneg _)
        (mem_univ i)
      simp only [hB', Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
      linarith [neg_abs_le (B i i)]
    · simp [hB', hij, hB i j hij]
  have hpat : ∀ i j, i ≠ j → (B i j ≠ 0 ↔ B' i j ≠ 0) := fun i j hij => by
    simp [hB', hij]
  have hirr' : IsIrreducible B' := fun i j => (access_iff_of_pattern hpat).1 (hirr i j)
  obtain ⟨r, y, hy, hyB⟩ := exists_pos_left_eigenvector hB'0 hirr'
  obtain ⟨r2, x, hx, hxB⟩ := exists_pos_left_eigenvector (B := B'ᵀ) (fun i j => hB'0 j i)
    hirr'.transpose
  rw [vecMul_transpose] at hxB
  have hyx : 0 < y ⬝ᵥ x := sum_pos (fun i _ => mul_pos (hy i) (hx i)) univ_nonempty
  have hrr : r2 = r := by
    have h1 : y ⬝ᵥ (B' *ᵥ x) = (y ᵥ* B') ⬝ᵥ x := dotProduct_mulVec _ _ _
    rw [hxB, hyB, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    exact mul_right_cancel₀ hyx.ne' h1
  subst hrr
  have hBx : B *ᵥ x = (r2 - c) • x := by
    have : B = B' - c • 1 := by simp [hB']
    rw [this, sub_mulVec, hxB, smul_mulVec, one_mulVec, sub_smul]
  have hyB' : y ᵥ* B = (r2 - c) • y := by
    have : B = B' - c • 1 := by simp [hB']
    rw [this, vecMul_sub, hyB, vecMul_smul, vecMul_one, sub_smul]
  have hle : ∀ μ ∈ spectrum ℂ (B.map Complex.ofReal), μ.re ≤ r2 - c := by
    intro μ hμ
    obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_mulVec _ μ).1 hμ
    have hμ' : μ + c ∈ spectrum ℂ (B'.map Complex.ofReal) := by
      rw [mem_spectrum_iff_exists_mulVec]
      refine ⟨v, hv0, ?_⟩
      have : B'.map Complex.ofReal = B.map Complex.ofReal + (c : ℂ) • 1 := by
        ext i j; by_cases hij : i = j <;> simp [hB', hij]
      rw [this, add_mulVec, hv, smul_mulVec, one_mulVec, add_smul]
    have := norm_le_of_pos_left_eigenvector hB'0 hy hyB hμ'
    have h2 : (μ + c).re ≤ ‖μ + c‖ := Complex.re_le_norm _
    simp only [Complex.add_re, Complex.ofReal_re] at h2
    linarith
  have hmem : ((r2 - c : ℝ) : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
    obtain ⟨i0⟩ := ‹Nonempty n›
    exact mem_spectrum_of_vecMul (fun h => (hy i0).ne' (congrFun h i0)) hyB'
  have hζ : specAbs (B.map Complex.ofReal) = r2 - c := specAbs_eq_of hmem hle
  rw [hζ]
  exact ⟨⟨x, hx, hBx⟩, ⟨y, hy, hyB'⟩, hle, hmem⟩

/-- Zeros propagate: if `w ≥ 0` and `(B w)_i ≤ 0` whenever `w_i = 0`, then `w_i = 0` and an edge
`i → j` force `w_j = 0`. -/
lemma eq_zero_of_access {B : Matrix n n ℝ} (hB : IsMetzlerR B) {w : n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hBw : ∀ i, w i = 0 → (B *ᵥ w) i ≤ 0) {i j : n} (hij : Access B i j) (hi : w i = 0) :
    w j = 0 := by
  induction hij with
  | refl => exact hi
  | tail _ hbc ih =>
    rename_i b c _
    have hb := ih
    have hterm : ∀ k ∈ (univ : Finset n), 0 ≤ B b k * w k := fun k _ => by
      by_cases hk : k = b
      · subst hk; simp [hb]
      · exact mul_nonneg (hB b k (Ne.symm hk)) (hw k)
    have hsum : ∑ k, B b k * w k = 0 :=
      le_antisymm (by simpa [mulVec, dotProduct] using hBw b hb) (sum_nonneg hterm)
    have := (sum_eq_zero_iff_of_nonneg hterm).1 hsum c (mem_univ c)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hbc.2
    · exact h

/-- For irreducible `B`: a nonnegative `w` with `(B w)_i ≤ 0` wherever `w_i = 0` is either zero
or positive. -/
lemma pos_or_eq_zero {B : Matrix n n ℝ} (hB : IsMetzlerR B) (hirr : IsIrreducible B)
    {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (hBw : ∀ i, w i = 0 → (B *ᵥ w) i ≤ 0) :
    w = 0 ∨ ∀ i, 0 < w i := by
  by_cases h : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (funext fun j => eq_zero_of_access hB hw hBw (hirr i j) hi)
  · push Not at h
    exact Or.inr fun i => lt_of_le_of_ne (hw i) (Ne.symm (h i))

/-- Geometric simplicity (real vectors). -/
lemma eq_smul_of_mulVec_eq_zero_real [Nonempty n] {B : Matrix n n ℝ} (hB : IsMetzlerR B)
    (hirr : IsIrreducible B) {x : n → ℝ} (hx : ∀ i, 0 < x i) (hBx : B *ᵥ x = 0) {u : n → ℝ}
    (hBu : B *ᵥ u = 0) : ∃ t : ℝ, u = t • x := by
  obtain ⟨k, -, hk⟩ := exists_min_image univ (fun i => u i / x i) univ_nonempty
  set t := u k / x k
  set w := u - t • x with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    have := hk i (mem_univ i)
    rw [div_le_div_iff₀ (hx k) (hx i)] at this
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ (hx k)]
    linarith
  have hBw : B *ᵥ w = 0 := by rw [hw, mulVec_sub, mulVec_smul, hBu, hBx, smul_zero, sub_zero]
  have hwk : w k = 0 := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
    field_simp [(hx k).ne']
    ring
  rcases pos_or_eq_zero hB hirr hw0 (fun i _ => by rw [hBw]; rfl) with h | h
  · exact ⟨t, by rw [← sub_eq_zero]; exact h⟩
  · exact absurd hwk (h k).ne'

/-- Geometric simplicity (complex vectors): the null space of an irreducible Metzler matrix with
a positive null vector `x` is spanned by `x`. -/
lemma eq_smul_of_mulVec_eq_zero [Nonempty n] {B : Matrix n n ℝ} (hB : IsMetzlerR B)
    (hirr : IsIrreducible B) {x : n → ℝ} (hx : ∀ i, 0 < x i) (hBx : B *ᵥ x = 0) {u : n → ℂ}
    (hBu : B.map Complex.ofReal *ᵥ u = 0) : ∃ t : ℂ, u = t • (fun i => (x i : ℂ)) := by
  have hre : B *ᵥ (fun i => (u i).re) = 0 := funext fun i => by
    have := congrArg Complex.re (congrFun hBu i)
    simpa [mulVec, dotProduct, Complex.re_sum] using this
  have him : B *ᵥ (fun i => (u i).im) = 0 := funext fun i => by
    have := congrArg Complex.im (congrFun hBu i)
    simpa [mulVec, dotProduct, Complex.im_sum] using this
  obtain ⟨a, ha⟩ := eq_smul_of_mulVec_eq_zero_real hB hirr hx hBx hre
  obtain ⟨b, hb⟩ := eq_smul_of_mulVec_eq_zero_real hB hirr hx hBx him
  refine ⟨⟨a, b⟩, funext fun i => ?_⟩
  have h1 := congrFun ha i
  have h2 := congrFun hb i
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  apply Complex.ext <;> simp [h1, h2]

/-- **Lemma 3.2** (irreducible case): if `B` is irreducible Metzler with `ζ(B) < 0`, then `B` is
nonsingular and `B⁻¹ ≪ 0`. -/
theorem inv_neg_of_specAbs_neg [Nonempty n] {B : Matrix n n ℝ} (hB : IsMetzlerR B)
    (hirr : IsIrreducible B) (hζ : specAbs (B.map Complex.ofReal) < 0) :
    IsUnit B.det ∧ ∀ i j, B⁻¹ i j < 0 := by
  obtain ⟨⟨x, hx, hBx⟩, -, hle, -⟩ := perron_frobenius hB hirr
  set ζ := specAbs (B.map Complex.ofReal)
  have hdet : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h0' : (B.map Complex.ofReal).det = 0 := by
      have := RingHom.map_det Complex.ofRealHom B
      rw [h0, map_zero] at this
      exact this.symm
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0'
    have hmem : (0 : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) :=
      (mem_spectrum_iff_exists_mulVec _ 0).2 ⟨v, hv0, by simpa using hv⟩
    have := hle 0 hmem
    simp at this
    linarith
  refine ⟨hdet, fun i j => ?_⟩
  -- `u = -B⁻¹ e_j` solves `B u = -e_j`
  set e : n → ℝ := Pi.single j 1
  set u : n → ℝ := -(B⁻¹ *ᵥ e) with hu
  have hBu : B *ᵥ u = -e := by
    rw [hu, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have he0 : ∀ k, 0 ≤ e k := fun k => by
    simp only [e, Pi.single_apply]; split_ifs <;> norm_num
  -- `u ≥ 0`
  have hu0 : ∀ k, 0 ≤ u k := by
    obtain ⟨k, -, hk⟩ := exists_max_image univ (fun k => -u k / x k) univ_nonempty
    set t := -u k / x k
    by_cases ht : t ≤ 0
    · intro l
      have := (hk l (mem_univ l)).trans ht
      rw [div_nonpos_iff] at this
      rcases this with h | h
      · linarith [h.2, hx l]
      · linarith [h.1]
    · exfalso
      push Not at ht
      set w := u + t • x with hw
      have hw0 : ∀ l, 0 ≤ w l := fun l => by
        have := hk l (mem_univ l)
        rw [div_le_div_iff₀ (hx l) (hx k)] at this
        simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
        have : -u l ≤ -u k / x k * x l := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (hx k)]; linarith
        linarith
      have hwk : w k = 0 := by
        simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
        field_simp [(hx k).ne']
        ring
      have hBw : B *ᵥ w = -e + (t * ζ) • x := by
        rw [hw, mulVec_add, hBu, mulVec_smul, hBx, smul_smul]
      have h1 : (B *ᵥ w) k < 0 := by
        rw [hBw]
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        have : t * ζ * x k < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht hζ) (hx k)
        linarith [he0 k]
      have h2 : 0 ≤ (B *ᵥ w) k := by
        refine sum_nonneg fun l _ => ?_
        by_cases hl : l = k
        · subst hl; simp [hwk]
        · exact mul_nonneg (hB k l (Ne.symm hl)) (hw0 l)
      linarith
  -- `u ≫ 0`
  have hne : u ≠ 0 := fun h => by
    have := congrFun hBu j
    rw [h, mulVec_zero] at this
    simp [e] at this
  rcases pos_or_eq_zero hB hirr hu0 (fun k _ => by rw [hBu]; simp [he0 k]) with h | h
  · exact absurd h hne
  · have := h i
    simp only [hu, Pi.neg_apply, neg_pos] at this
    have he : (B⁻¹ *ᵥ e) i = B⁻¹ i j := by simp [e, mulVec, dotProduct, Pi.single_apply]
    rwa [he] at this

end Reducible

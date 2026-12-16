import Reducible.Main

/-!
# Theorem 3.4 (Rothblum index theorem) as a corollary of Theorem 3.1

The spectral abscissa `ζ(B)` of a Metzler matrix `B` is an eigenvalue, and its index, defined (as
in the paper) as the order of `ζ(B)` as a pole of the resolvent `(B - zI)⁻¹`, is the length of the
longest chain of classes of `B`.

The proof follows the paper: apply Theorem 3.1 with `Ω = ℂ` and `A(z) = B - zI`. Adding a multiple
of the identity changes neither the classes nor which classes are basic, and
`ζ(A_{γ,γ}(s)) = ζ(B_{γ,γ}) - s` has derivative `-1`.
-/

open Set Filter Matrix Finset Topology

set_option linter.unusedSectionVars false

namespace Reducible

open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

section Shift

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma mem_spectrum_sub_smul_one (B : Matrix m m ℂ) (c μ : ℂ) :
    μ ∈ spectrum ℂ (B - c • 1) ↔ μ + c ∈ spectrum ℂ B := by
  rw [mem_spectrum_iff_det, mem_spectrum_iff_det]
  have : μ • (1 : Matrix m m ℂ) - (B - c • 1) = (μ + c) • 1 - B := by rw [add_smul]; abel
  rw [this]

/-- `ζ(B - sI) = ζ(B) - s`. -/
lemma specAbs_sub_smul_one [Nonempty m] (B : Matrix m m ℂ) (s : ℝ) :
    specAbs (B - (s : ℂ) • 1) = specAbs B - s := by
  apply le_antisymm
  · obtain ⟨μ, hμ, h⟩ := exists_re_eq_specAbs (B - (s : ℂ) • 1)
    rw [← h]
    have := re_le_specAbs B ((mem_spectrum_sub_smul_one B s μ).1 hμ)
    rw [Complex.add_re, Complex.ofReal_re] at this; linarith
  · obtain ⟨μ, hμ, h⟩ := exists_re_eq_specAbs B
    have hμ' : μ - s ∈ spectrum ℂ (B - (s : ℂ) • 1) := by
      rw [mem_spectrum_sub_smul_one]; simpa using hμ
    have := re_le_specAbs _ hμ'
    rw [Complex.sub_re, Complex.ofReal_re, h] at this; linarith

end Shift

variable {B : Matrix n n ℂ} {c : ℂ}

lemma access_sub_smul_one {i j : n} : Access (B - c • 1) i j ↔ Access B i j :=
  (access_iff_of_pattern fun a b hab => by simp [hab]).symm

lemma classSet_sub_smul_one (i : n) : classSet (B - c • 1) i = classSet B i := by
  ext j; simp only [classSet, Set.mem_ofPred_eq, Comm, access_sub_smul_one]

lemma blockOf_sub_smul_one (S : Set n) : blockOf (B - c • 1) S = blockOf B S - c • 1 := by
  ext a b; simp [blockOf, Matrix.one_apply, Subtype.ext_iff]

lemma isBasic_sub_smul_one (s : ℝ) (i : n) : IsBasic (B - (s : ℂ) • 1) i ↔ IsBasic B i := by
  have : Nonempty n := ⟨i⟩
  unfold IsBasic classBlock
  rw [← blockOf, ← blockOf, classSet_sub_smul_one, blockOf_sub_smul_one, specAbs_sub_smul_one,
    specAbs_sub_smul_one]
  constructor <;> intro h <;> linarith

lemma maxChainLength_sub_smul_one (s : ℝ) :
    maxChainLength (B - (s : ℂ) • 1) = maxChainLength B := by
  have hc : ∀ l, IsChain (B - (s : ℂ) • 1) l ↔ IsChain B l := by
    intro l
    unfold IsChain StrictAccess
    simp only [access_sub_smul_one]
  have hl : ∀ l, chainLength (B - (s : ℂ) • 1) l = chainLength B l := by
    intro l
    unfold chainLength
    exact List.countP_congr fun i _ => by simp only [decide_eq_true_eq]; exact isBasic_sub_smul_one s i
  unfold maxChainLength
  simp only [hc, hl]

/-- **Theorem 3.4 (Rothblum).** The spectral abscissa of a Metzler matrix `B` is an eigenvalue,
and it is a pole of the resolvent `(B - zI)⁻¹` of order equal to the length of the longest chain
of classes of `B`. -/
theorem rothblum [Nonempty n] (hB : IsMetzler B) :
    (specAbs B : ℂ) ∈ spectrum ℂ B ∧
    IsPoleOfOrder (fun z => (B - z • 1)⁻¹) (specAbs B) (maxChainLength B) := by
  set α := specAbs B
  set A : ℂ → Matrix n n ℂ := fun z => B - z • 1 with hA
  have hpole := (theorem_3_1 (Ω := univ) isOpen_univ (A := A)
    (fun i j => by simp only [A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop)
    0 0 (fun _ => le_rfl) (fun _ => le_rfl) (α := α) (mem_univ _)
    (fun s _ => ⟨fun i j => by by_cases h : i = j <;> [subst h; skip] <;> simp [A, *, hB.1],
      fun i j hij => by simp [A, hij, hB.2 i j hij]⟩)
    (by simp only [A]; rw [specAbs_sub_smul_one]; ring)
    (fun i j hij z _ => by
      have hne : i ≠ j := fun h => hij (h ▸ Access.refl _ _)
      have : B i j = 0 := by
        by_contra h; exact hij (Access.of_ne hne (by simpa [A, hne] using h))
      simp [A, hne, this])
    (Or.inr fun i _ => ⟨-1, by norm_num, Or.inl (by
      have : (fun s : ℝ => specAbs (blockOf (A s) (classSet (A α) i))) =
          fun s => specAbs (blockOf B (classSet (A α) i)) - s := by
        funext s
        simp only [A, blockOf_sub_smul_one]
        rw [specAbs_sub_smul_one]
      rw [this]
      exact ((hasDerivAt_const α _).sub (hasDerivAt_id α)).hasDerivWithinAt |>.congr_deriv
        (by simp))⟩)).1.2
  rw [show A α = B - (α : ℂ) • 1 from rfl, maxChainLength_sub_smul_one] at hpole
  refine ⟨?_, hpole⟩
  -- `ζ(B)` is an eigenvalue: otherwise the resolvent would be continuous at `ζ(B)`
  by_contra hnot
  rw [mem_spectrum_iff_det] at hnot
  obtain ⟨hd, L, hL0, hL⟩ := hpole
  have hdet : (B - (α : ℂ) • 1).det ≠ 0 := by
    intro h; apply hnot
    rw [show (α : ℂ) • (1 : Matrix n n ℂ) - B = -(B - (α : ℂ) • 1) by abel, det_neg, h, mul_zero]
  have hcont : Continuous fun z : ℂ => B - z • 1 := continuous_const.sub (continuous_id.smul
    continuous_const)
  have hinv : ContinuousAt Inv.inv (B - (α : ℂ) • 1) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have h1 : Tendsto (fun z : ℂ => (B - z • 1)⁻¹) (𝓝[≠] (α : ℂ)) (𝓝 (B - (α : ℂ) • 1)⁻¹) :=
    (hinv.tendsto.comp (hcont.tendsto _)).mono_left nhdsWithin_le_nhds
  have h2 := (tendsto_pow_sub (a := (α : ℂ)) (maxChainLength B)).smul h1
  have hd0 : maxChainLength B ≠ 0 := by omega
  simp only [hd0, ite_false, zero_smul] at h2
  exact hL0 (tendsto_nhds_unique hL h2)

end Reducible

import Reducible.SpecAbsDeriv

/-!
# Proposition 2.1: the irreducible case

Let `A : Ω → ℂ^{N×N}` be holomorphic, `α ∈ Ω` real, `A(s)` Metzler for real `s ∈ Ω`,
`ζ(A(α)) = 0`, `A(α)` irreducible, and `ζ(A(s))` with a nonzero one-sided derivative at `α`.
Then `ζ(A(s))` is differentiable at `α` with nonzero derivative `D`, `α` is a simple pole of
`A(z)⁻¹`, and the residue `lim (z - α) A(z)⁻¹` is positive if `D > 0` and negative if `D < 0`.

Compared with the paper, irreducibility is assumed only at `α` (the paper assumes it for all real
`s ∈ Ω`), and `Ω` need not be connected nor `A` somewhere nonsingular: the conclusions are local
and imply that `A(z)` is nonsingular near `α`.
-/

open Set Filter Matrix Finset Topology

set_option linter.unusedSectionVars false

namespace Reducible

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma map_re_map_ofReal {M : Matrix n n ℂ} (h : ∀ i j, (M i j).im = 0) :
    (M.map Complex.re).map Complex.ofReal = M := by
  ext i j; apply Complex.ext <;> simp [h i j]

lemma ofReal_vecMul (v : n → ℝ) (M : Matrix n n ℝ) :
    (fun i => (v i : ℂ)) ᵥ* M.map Complex.ofReal = fun i => ((v ᵥ* M) i : ℂ) := by
  ext j; simp [vecMul, dotProduct]

lemma ofReal_mulVec (M : Matrix n n ℝ) (v : n → ℝ) :
    M.map Complex.ofReal *ᵥ (fun i => (v i : ℂ)) = fun i => ((M *ᵥ v) i : ℂ) := by
  ext j; simp [mulVec, dotProduct]

lemma ofReal_dotProduct (v w : n → ℝ) :
    (fun i => (v i : ℂ)) ⬝ᵥ (fun i => (w i : ℂ)) = ((v ⬝ᵥ w : ℝ) : ℂ) := by
  simp [dotProduct]

/-- Entrywise convergence of matrices. -/
lemma tendsto_matrix_iff {ι R : Type*} [TopologicalSpace R] {l : Filter ι}
    {f : ι → Matrix n n R} {M : Matrix n n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun t => f t i j) l (𝓝 (M i j)) := by
  constructor
  · intro h i j
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j
  · intro h
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j

/-- **Proposition 2.1.** -/
theorem proposition_2_1 [Nonempty n] {Ω : Set ℂ} (hΩ : IsOpen Ω) {A : ℂ → Matrix n n ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) Ω) {α : ℝ} (hα : (α : ℂ) ∈ Ω)
    (hMetz : ∀ s : ℝ, (s : ℂ) ∈ Ω → IsMetzler (A s))
    (hzero : specAbs (A α) = 0)
    (hirr : IsIrreducible (A α))
    (hderiv : ∃ c ≠ 0, HasDerivWithinAt (fun s : ℝ => specAbs (A s)) c (Ici α) α ∨
      HasDerivWithinAt (fun s : ℝ => specAbs (A s)) c (Iic α) α) :
    ∃ D : ℝ, D ≠ 0 ∧ HasDerivAt (fun s : ℝ => specAbs (A s)) D α ∧
      (∀ᶠ z in 𝓝[≠] (α : ℂ), IsUnit (A z).det) ∧
      ∃ R : Matrix n n ℝ,
        Tendsto (fun z : ℂ => (z - (α : ℂ)) • (A z)⁻¹) (𝓝[≠] (α : ℂ)) (𝓝 (R.map Complex.ofReal)) ∧
        (0 < D → ∀ i j, 0 < R i j) ∧ (D < 0 → ∀ i j, R i j < 0) := by
  set B : ℝ → Matrix n n ℝ := fun s => (A s).map Complex.re with hBdef
  have hΩα : ∀ᶠ s : ℝ in 𝓝 α, (s : ℂ) ∈ Ω :=
    Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hα)
  have hAB : ∀ s : ℝ, (s : ℂ) ∈ Ω → A s = (B s).map Complex.ofReal := fun s hs =>
    (map_re_map_ofReal (hMetz s hs).1).symm
  have hMB : ∀ s : ℝ, (s : ℂ) ∈ Ω → IsMetzlerR (B s) := fun s hs i j hij =>
    (hMetz s hs).2 i j hij
  -- entrywise derivatives
  set A' : Matrix n n ℂ := fun i j => deriv (fun z => A z i j) α with hA'
  have hdA : ∀ i j, HasDerivAt (fun z => A z i j) (A' i j) α := fun i j =>
    ((hA i j).differentiableAt (hΩ.mem_nhds hα)).hasDerivAt
  have hA'im : ∀ i j, (A' i j).im = 0 := by
    intro i j
    have h1 : HasDerivAt (fun s : ℝ => (-Complex.I * A s i j).re) (-Complex.I * A' i j).re α :=
      ((hdA i j).const_mul (-Complex.I)).real_of_complex
    have h2 : HasDerivAt (fun s : ℝ => (-Complex.I * A s i j).re) 0 α := by
      refine (hasDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hΩα] with s hs
      simp [(hMetz s hs).1 i j]
    have := h1.unique h2
    simpa using this
  set B' : Matrix n n ℝ := A'.map Complex.re with hB'
  have hA'B' : A' = B'.map Complex.ofReal := (map_re_map_ofReal hA'im).symm
  have hdB : ∀ i j, HasDerivAt (fun s : ℝ => B s i j) (B' i j) α := fun i j =>
    (hdA i j).real_of_complex
  have hcont : Tendsto B (𝓝 α) (𝓝 (B α)) :=
    tendsto_matrix_iff.2 fun i j => (hdB i j).continuousAt.tendsto
  have hslope : Tendsto (fun s => (s - α)⁻¹ • (B s - B α)) (𝓝[≠] α) (𝓝 B') := by
    refine tendsto_matrix_iff.2 fun i j => ?_
    have := hasDerivAt_iff_tendsto_slope.1 (hdB i j)
    refine this.congr fun s => ?_
    simp [slope_def_field, div_eq_inv_mul]
  -- irreducibility near `α`
  have hpat0 : ∀ i j, i ≠ j → (A α i j ≠ 0 ↔ B α i j ≠ 0) := fun i j _ => by
    rw [hAB α hα]; simp
  have hirrB : IsIrreducible (B α) := fun i j => (access_iff_of_pattern hpat0).1 (hirr i j)
  have hev : ∀ᶠ s in 𝓝 α, IsMetzlerR (B s) ∧ IsIrreducible (B s) := by
    have hne : ∀ᶠ s in 𝓝 α, ∀ i j, B α i j ≠ 0 → B s i j ≠ 0 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases h : B α i j = 0
      · exact Eventually.of_forall fun s h' => absurd h h'
      · exact ((hdB i j).continuousAt.eventually_ne h).mono fun s hs _ => hs
    filter_upwards [hΩα, hne] with s hs hs2
    exact ⟨hMB s hs, fun i j => access_mono (fun a b _ hab => hs2 a b hab) (hirrB i j)⟩
  have hζ0 : specAbs ((B α).map Complex.ofReal) = 0 := by rw [← hAB α hα]; exact hzero
  obtain ⟨x, y, hx, hy, hBx, hyB, hD⟩ :=
    hasDerivAt_specAbs (hMB α hα) hirrB hζ0 hev hcont hslope
  set D := (y ⬝ᵥ (B' *ᵥ x)) / (y ⬝ᵥ x)
  have hDA : HasDerivAt (fun s : ℝ => specAbs (A s)) D α := by
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hΩα] with s hs
    rw [hAB s hs]
  -- `D` agrees with the one-sided derivative, so `D ≠ 0`
  have hDne : D ≠ 0 := by
    obtain ⟨c, hc, hc'⟩ := hderiv
    rcases hc' with h | h
    · have := (uniqueDiffOn_Ici α α (Set.mem_Ici.2 le_rfl)).eq_deriv _ hDA.hasDerivWithinAt h
      rwa [this]
    · have := (uniqueDiffOn_Iic α α (Set.mem_Iic.2 le_rfl)).eq_deriv _ hDA.hasDerivWithinAt h
      rwa [this]
  have hyx : 0 < y ⬝ᵥ x := sum_pos (fun i _ => mul_pos (hy i) (hx i)) univ_nonempty
  have hκD : y ⬝ᵥ (B' *ᵥ x) = D * (y ⬝ᵥ x) := by
    simp only [D]; field_simp
  -- apply the simple pole lemma
  set xc : n → ℂ := fun i => (x i : ℂ)
  set yc : n → ℂ := fun i => (y i : ℂ)
  set A1 : ℂ → Matrix n n ℂ := fun z => (z - α)⁻¹ • (A z - A α) with hA1
  have hA1t : Tendsto A1 (𝓝[≠] (α : ℂ)) (𝓝 A') := by
    refine tendsto_matrix_iff.2 fun i j => ?_
    have := hasDerivAt_iff_tendsto_slope.1 (hdA i j)
    refine this.congr fun z => ?_
    simp [hA1, slope_def_field, div_eq_inv_mul]
  have hAα : A α = (B α).map Complex.ofReal := hAB α hα
  have hy0 : yc ᵥ* A α = 0 := by
    rw [hAα, ofReal_vecMul, hyB]; ext; simp
  have hx0 : A α *ᵥ xc = 0 := by
    rw [hAα, ofReal_mulVec, hBx]; ext; simp
  have hker : ∀ u, A α *ᵥ u = 0 → ∃ t : ℂ, u = t • xc := fun u hu =>
    eq_smul_of_mulVec_eq_zero (hMB α hα) hirrB hx hBx (by rwa [← hAα])
  have hyxc : yc ⬝ᵥ xc ≠ 0 := by
    rw [ofReal_dotProduct]; exact_mod_cast hyx.ne'
  have hκ : yc ⬝ᵥ (A' *ᵥ xc) = ((y ⬝ᵥ (B' *ᵥ x) : ℝ) : ℂ) := by
    rw [hA'B', ofReal_mulVec, ofReal_dotProduct]
  have hκ0 : yc ⬝ᵥ (A' *ᵥ xc) ≠ 0 := by
    rw [hκ, hκD]; exact_mod_cast mul_ne_zero hDne hyx.ne'
  obtain ⟨hunit, hlim⟩ := tendsto_smul_inv_of_simple hy0 hker hx0 hyxc hA1t hκ0
  have heq : ∀ z : ℂ, z ≠ (α : ℂ) → A α + (z - α) • A1 z = A z := fun z hz => by
    simp only [hA1, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 hz), one_smul, add_sub_cancel]
  have hevne : ∀ᶠ z : ℂ in 𝓝[≠] (α : ℂ), z ≠ (α : ℂ) :=
    eventually_mem_nhdsWithin.mono fun z hz => hz
  set R : Matrix n n ℝ := (y ⬝ᵥ (B' *ᵥ x))⁻¹ • vecMulVec x y
  have hR : (yc ⬝ᵥ (A' *ᵥ xc))⁻¹ • vecMulVec xc yc = R.map Complex.ofReal := by
    rw [hκ]; ext i j; simp [R, vecMulVec, xc, yc]
  refine ⟨D, hDne, hDA, ?_, R, ?_, ?_, ?_⟩
  · filter_upwards [hunit, hevne] with z hz hz2
    rwa [heq z hz2] at hz
  · rw [← hR]
    refine hlim.congr' ?_
    filter_upwards [hevne] with z hz
    rw [heq z hz]
  · intro hDpos i j
    simp only [R, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [hκD]
    exact mul_pos (inv_pos.2 (mul_pos hDpos hyx)) (mul_pos (hx i) (hy j))
  · intro hDneg i j
    simp only [R, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [hκD]
    exact mul_neg_of_neg_of_pos (inv_lt_zero.2 (mul_neg_of_neg_of_pos hDneg hyx))
      (mul_pos (hx i) (hy j))

end Reducible

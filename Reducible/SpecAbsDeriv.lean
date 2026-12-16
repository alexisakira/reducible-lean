import Reducible.SimplePole

/-!
# Differentiability of the Perron root

Let `B(s)` be a family of real Metzler matrices, irreducible near `s = α`, with `B(s) → B₀` and
`(B(s) - B₀)/(s - α) → B'` as `s → α`, and with `ζ(B₀) = 0`. Let `x` and `y` be positive right and
left null vectors of `B₀`. Then `ζ(B(s))` is differentiable at `α` with derivative
`y B' x / y x`.

This replaces the continuity of the Perron vector (Lemma 2.3 of the paper, from Ortega 1972) by
a compactness argument: normalized positive left eigenvectors `y_s` of `B(s)` have the normalized
left null vector of `B₀` as their only cluster point.
-/

open Set Filter Matrix Finset Topology

set_option linter.unusedSectionVars false

namespace Reducible

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma abs_dotProduct_le_of_simplex {y : n → ℝ} (hy : y ∈ simplex n) (v : n → ℝ) :
    |y ⬝ᵥ v| ≤ ∑ i, |v i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h1 : y i ≤ 1 := hy.2 ▸ single_le_sum (fun j _ => hy.1 j) (mem_univ i)
  rw [abs_mul, abs_of_nonneg (hy.1 i)]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

lemma le_dotProduct_of_simplex {y : n → ℝ} (hy : y ∈ simplex n) {x : n → ℝ} {m : ℝ}
    (hm : ∀ i, m ≤ x i) : m ≤ y ⬝ᵥ x := by
  calc m = ∑ i, y i * m := by rw [← sum_mul, hy.2, one_mul]
    _ ≤ y ⬝ᵥ x := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hy.1 i)

/-- If `v(s) → 0` and `y(s)` stays in the simplex, then `y(s) ⬝ v(s) → 0`. -/
lemma tendsto_dotProduct_zero {ι : Type*} {l : Filter ι} {y : ι → n → ℝ} {v : ι → n → ℝ}
    (hy : ∀ᶠ s in l, y s ∈ simplex n) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun s => y s ⬝ᵥ v s) l (𝓝 0) := by
  have hsum : Tendsto (fun s => ∑ i, |v s i|) l (𝓝 0) := by
    have : Tendsto (fun s => ∑ i, |v s i|) l (𝓝 (∑ i : n, |(0 : n → ℝ) i|)) :=
      tendsto_finsetSum _ fun i _ => ((continuous_apply i).abs.tendsto _).comp hv
    simpa using this
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [hy] with s hs
  exact abs_dotProduct_le_of_simplex hs (v s)

/-- A positive vector rescaled into the simplex. -/
lemma smul_mem_simplex {y : n → ℝ} [Nonempty n] (hy : ∀ i, 0 < y i) :
    (∑ i, y i)⁻¹ • y ∈ simplex n := by
  have hs : 0 < ∑ i, y i := sum_pos (fun i _ => hy i) univ_nonempty
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hs.le) (hy i).le
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sum, inv_mul_cancel₀ hs.ne']

/-- **Derivative of the Perron root.** -/
theorem hasDerivAt_specAbs [Nonempty n] {B : ℝ → Matrix n n ℝ} {α : ℝ} {B' : Matrix n n ℝ}
    (hB0 : IsMetzlerR (B α)) (hirr0 : IsIrreducible (B α))
    (hζ0 : specAbs ((B α).map Complex.ofReal) = 0)
    (hev : ∀ᶠ s in 𝓝 α, IsMetzlerR (B s) ∧ IsIrreducible (B s))
    (hcont : Tendsto B (𝓝 α) (𝓝 (B α)))
    (hslope : Tendsto (fun s => (s - α)⁻¹ • (B s - B α)) (𝓝[≠] α) (𝓝 B')) :
    ∃ x y : n → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ B α *ᵥ x = 0 ∧ y ᵥ* B α = 0 ∧
      HasDerivAt (fun s => specAbs ((B s).map Complex.ofReal)) ((y ⬝ᵥ (B' *ᵥ x)) / (y ⬝ᵥ x)) α := by
  set B0 := B α
  set ζ : ℝ → ℝ := fun s => specAbs ((B s).map Complex.ofReal) with hζdef
  obtain ⟨⟨x, hx, hBx⟩, ⟨y1, hy1, hy1B⟩, -, -⟩ := perron_frobenius hB0 hirr0
  rw [hζ0, zero_smul] at hBx hy1B
  set y := (∑ i, y1 i)⁻¹ • y1 with hydef
  have hys : y ∈ simplex n := smul_mem_simplex hy1
  have hy : ∀ i, 0 < y i := fun i => by
    simp only [hydef, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 (sum_pos (fun j _ => hy1 j) univ_nonempty)) (hy1 i)
  have hyB : y ᵥ* B0 = 0 := by rw [hydef, smul_vecMul, hy1B, smul_zero]
  -- uniqueness of the normalized left null vector
  have huniq : ∀ v ∈ simplex n, v ᵥ* B0 = 0 → v = y := by
    intro v hv hvB
    have hT : IsMetzlerR B0ᵀ := fun i j hij => hB0 j i (Ne.symm hij)
    obtain ⟨t, ht⟩ := eq_smul_of_mulVec_eq_zero_real hT hirr0.transpose hy
      (by rw [mulVec_transpose]; exact hyB) (u := v) (by rw [mulVec_transpose]; exact hvB)
    have h1 : t = 1 := by
      have := congrArg (fun w : n → ℝ => ∑ i, w i) ht
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hv.2, hys.2, mul_one] at this
      exact this.symm
    rw [ht, h1, one_smul]
  -- the left eigenvectors `y_s`
  have hex : ∀ s, ∃ v : n → ℝ, (IsMetzlerR (B s) ∧ IsIrreducible (B s)) →
      v ∈ simplex n ∧ v ᵥ* B s = ζ s • v := by
    intro s
    by_cases hs : IsMetzlerR (B s) ∧ IsIrreducible (B s)
    · obtain ⟨-, ⟨v, hv, hvB⟩, -, -⟩ := perron_frobenius hs.1 hs.2
      exact ⟨(∑ i, v i)⁻¹ • v, fun _ => ⟨smul_mem_simplex hv,
        by rw [smul_vecMul, hvB, smul_comm]⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose ys hys' using hex
  have hysev : ∀ᶠ s in 𝓝 α, ys s ∈ simplex n ∧ ys s ᵥ* B s = ζ s • ys s :=
    hev.mono fun s hs => hys' s hs
  -- `ζ(s) (y_s ⬝ x) = y_s ⬝ ((B s - B₀) x)`
  have hkey : ∀ᶠ s in 𝓝 α, ζ s * (ys s ⬝ᵥ x) = ys s ⬝ᵥ ((B s - B0) *ᵥ x) := by
    filter_upwards [hysev] with s hs
    rw [sub_mulVec, hBx, sub_zero, dotProduct_mulVec, hs.2, smul_dotProduct, smul_eq_mul]
  obtain ⟨i0, -, hi0⟩ := exists_min_image univ x univ_nonempty
  set m := x i0
  have hm : 0 < m := hx i0
  have hmx : ∀ i, m ≤ x i := fun i => hi0 i (mem_univ i)
  have hysx : ∀ᶠ s in 𝓝 α, m ≤ ys s ⬝ᵥ x :=
    hysev.mono fun s hs => le_dotProduct_of_simplex hs.1 hmx
  -- continuity of `ζ` at `α`
  have hζc : Tendsto ζ (𝓝 α) (𝓝 0) := by
    have hBx' : Tendsto (fun s => (B s - B0) *ᵥ x) (𝓝 α) (𝓝 0) := by
      have hc : Continuous fun M : Matrix n n ℝ => (M - B0) *ᵥ x :=
        (continuous_id.sub continuous_const).matrix_mulVec continuous_const
      have := (hc.tendsto B0).comp hcont
      simpa [Function.comp_def] using this
    have h1 := tendsto_dotProduct_zero (hysev.mono fun s hs => hs.1) hBx'
    have h2 : Tendsto (fun s => ys s ⬝ᵥ ((B s - B0) *ᵥ x) / (ys s ⬝ᵥ x)) (𝓝 α) (𝓝 0) := by
      have h3 : Tendsto (fun s => ‖ys s ⬝ᵥ ((B s - B0) *ᵥ x)‖ / m) (𝓝 α) (𝓝 0) := by
        simpa using h1.norm.div_const m
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [hysx] with s hs
      rw [norm_div, Real.norm_of_nonneg (hm.le.trans hs)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hm hs
    refine h2.congr' ?_
    filter_upwards [hkey, hysx] with s hs hs2
    rw [← hs, mul_div_assoc, div_self (hm.trans_le hs2).ne', mul_one]
  -- `y_s → y`
  have hyt : Tendsto ys (𝓝[≠] α) (𝓝 y) := by
    refine isCompact_simplex.tendsto_nhds_of_unique_mapClusterPt
      (nhdsWithin_le_nhds (hysev.mono fun s hs => hs.1)) fun v hv hcl => huniq v hv ?_
    -- `y_s B₀ = y_s (B₀ - B s) + ζ(s) y_s → 0`
    have hlim : Tendsto (fun s => ys s ᵥ* B0) (𝓝[≠] α) (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro j
      have hcol : Tendsto (fun s => fun i => (B0 - B s) i j) (𝓝 α) (𝓝 0) := by
        have hc : Continuous fun M : Matrix n n ℝ => fun i => (B0 - M) i j := by
          refine continuous_pi fun i => ?_
          exact (continuous_const.sub continuous_id).matrix_elem i j
        have := (hc.tendsto B0).comp hcont
        simp only [Matrix.sub_apply, sub_self] at this
        exact this
      have h1 := tendsto_dotProduct_zero (hysev.mono fun s hs => hs.1) hcol
      have h2 : Tendsto (fun s => ζ s * ys s j) (𝓝 α) (𝓝 0) := by
        have h3 : Tendsto (fun s => ‖ζ s‖) (𝓝 α) (𝓝 0) := by simpa using hζc.norm
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [hysev] with s hs
        have h1 : ys s j ≤ 1 := hs.1.2 ▸ single_le_sum (fun k _ => hs.1.1 k) (mem_univ j)
        rw [norm_mul, Real.norm_of_nonneg (hs.1.1 j)]
        exact mul_le_of_le_one_right (norm_nonneg _) h1
      have := (h1.add h2).mono_left (nhdsWithin_le_nhds (s := {α}ᶜ))
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hysev] with s hs
      have := congrFun hs.2 j
      simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply] at this ⊢
      rw [← this]
      simp only [mul_sub, sum_sub_distrib]
      ring
    have hcl2 : MapClusterPt (v ᵥ* B0) (𝓝[≠] α) (fun s => ys s ᵥ* B0) :=
      hcl.continuousAt_comp (f := fun w => w ᵥ* B0)
        ((continuous_vecMul B0).continuousAt)
    have := ClusterPt.mono hcl2 hlim
    exact eq_of_nhds_neBot this.neBot
  -- the slope
  have hyx : 0 < y ⬝ᵥ x := sum_pos (fun i _ => mul_pos (hy i) (hx i)) univ_nonempty
  refine ⟨x, y, hx, hy, hBx, hyB, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun s => (ys s ⬝ᵥ (((s - α)⁻¹ • (B s - B0)) *ᵥ x)) / (ys s ⬝ᵥ x))
      (𝓝[≠] α) (𝓝 ((y ⬝ᵥ (B' *ᵥ x)) / (y ⬝ᵥ x))) := by
    have hc : Continuous fun p : (n → ℝ) × Matrix n n ℝ => p.1 ⬝ᵥ (p.2 *ᵥ x) :=
      continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_const)
    have h1 := (hc.tendsto (y, B')).comp (hyt.prodMk_nhds hslope)
    have h2 : Tendsto (fun s => ys s ⬝ᵥ x) (𝓝[≠] α) (𝓝 (y ⬝ᵥ x)) :=
      ((continuous_id.dotProduct continuous_const).tendsto y).comp hyt
    exact h1.div h2 hyx.ne'
  refine ht.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hkey, nhdsWithin_le_nhds hysx, self_mem_nhdsWithin]
    with s hs hs2 hsa
  have hsa' : s - α ≠ 0 := sub_ne_zero.2 hsa
  have hζα : ζ α = 0 := hζ0
  rw [slope_def_field, hζα, sub_zero, smul_mulVec, dotProduct_smul, smul_eq_mul, ← hs]
  field_simp [(hm.trans_le hs2).ne']

end Reducible

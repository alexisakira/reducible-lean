import Reducible.Metzler

/-!
# A simple pole of a matrix inverse (Keldysh's theorem for simple eigenvalues)

Let `A(z) = A₀ + (z - a) A₁(z)` with `A₁(z) → A₁(a)` as `z → a`. Assume that the null space of
`A₀` is spanned by `x`, that `y` is a left null vector of `A₀` with `y ⬝ x ≠ 0`, and that
`κ = y A₁(a) x ≠ 0`. Then `A(z)` is nonsingular near `a` (except at `a`), and
`(z - a) A(z)⁻¹ → κ⁻¹ x y` as `z → a`.

This is the part of Keldysh's theorem (Lemma 2.4 of the paper, from Beyn 2012) that the paper
uses. Our proof is elementary: `C = A₀ + x yᵀ` is nonsingular, and the Sherman–Morrison formula
expresses `A(z)⁻¹` through `(C + (z - a) A₁(z))⁻¹`.
-/

open Set Filter Matrix Finset Topology

set_option linter.unusedSectionVars false

namespace Reducible

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma vecMulVec_mulVec' (u v w : n → ℂ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, mul_comm, mul_left_comm]

/-- `C = A₀ + x yᵀ` is nonsingular. -/
lemma det_add_vecMulVec_ne_zero {A0 : Matrix n n ℂ} {x y : n → ℂ} (hy : y ᵥ* A0 = 0)
    (hker : ∀ u, A0 *ᵥ u = 0 → ∃ t : ℂ, u = t • x) (hyx : y ⬝ᵥ x ≠ 0) :
    (A0 + vecMulVec x y).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu0, hu⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [add_mulVec, vecMulVec_mulVec'] at hu
  have h1 : y ⬝ᵥ u = 0 := by
    have := congrArg (y ⬝ᵥ ·) hu
    simp only [dotProduct_add, dotProduct_smul, dotProduct_mulVec, hy, zero_dotProduct,
      smul_eq_mul, zero_add, dotProduct_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hyx
  rw [h1, zero_smul, add_zero] at hu
  obtain ⟨t, rfl⟩ := hker u hu
  rw [dotProduct_smul, smul_eq_mul] at h1
  have ht : t = 0 := (mul_eq_zero.1 h1).resolve_right hyx
  exact hu0 (by rw [ht, zero_smul])

/-- **Simple pole of `A(z)⁻¹`.** -/
theorem tendsto_smul_inv_of_simple {A0 : Matrix n n ℂ} {x y : n → ℂ} (hy : y ᵥ* A0 = 0)
    (hker : ∀ u, A0 *ᵥ u = 0 → ∃ t : ℂ, u = t • x) (hx : A0 *ᵥ x = 0) (hyx : y ⬝ᵥ x ≠ 0)
    {a : ℂ} {A1 : ℂ → Matrix n n ℂ} {A1a : Matrix n n ℂ}
    (hA1 : Tendsto A1 (𝓝[≠] a) (𝓝 A1a)) (hκ : y ⬝ᵥ (A1a *ᵥ x) ≠ 0) :
    (∀ᶠ z in 𝓝[≠] a, IsUnit (A0 + (z - a) • A1 z).det) ∧
    Tendsto (fun z => (z - a) • (A0 + (z - a) • A1 z)⁻¹) (𝓝[≠] a)
      (𝓝 ((y ⬝ᵥ (A1a *ᵥ x))⁻¹ • vecMulVec x y)) := by
  set C := A0 + vecMulVec x y with hC
  have hCdet : C.det ≠ 0 := det_add_vecMulVec_ne_zero hy hker hyx
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hCdet
  set κ := y ⬝ᵥ (A1a *ᵥ x)
  set s := y ⬝ᵥ x
  -- `C x = s x` and `y C = s y`
  have hCx : C *ᵥ x = s • x := by rw [hC, add_mulVec, hx, vecMulVec_mulVec', zero_add]
  have hyC : y ᵥ* C = s • y := by rw [hC, vecMul_add, hy, vecMul_vecMulVec, zero_add]
  have hCix : C⁻¹ *ᵥ x = s⁻¹ • x := by
    have : C⁻¹ *ᵥ (C *ᵥ x) = x := by rw [mulVec_mulVec, nonsing_inv_mul _ hCu, one_mulVec]
    rw [hCx, mulVec_smul] at this
    calc C⁻¹ *ᵥ x = s⁻¹ • (s • (C⁻¹ *ᵥ x)) := by rw [smul_smul, inv_mul_cancel₀ hyx, one_smul]
      _ = s⁻¹ • x := by rw [this]
  have hyCi : y ᵥ* C⁻¹ = s⁻¹ • y := by
    have : (y ᵥ* C) ᵥ* C⁻¹ = y := by rw [vecMul_vecMul, mul_nonsing_inv _ hCu, vecMul_one]
    rw [hyC, smul_vecMul] at this
    calc y ᵥ* C⁻¹ = s⁻¹ • (s • (y ᵥ* C⁻¹)) := by rw [smul_smul, inv_mul_cancel₀ hyx, one_smul]
      _ = s⁻¹ • y := by rw [this]
  -- `C(z) = C + (z - a) A₁(z) → C`
  set Cz : ℂ → Matrix n n ℂ := fun z => C + (z - a) • A1 z with hCz
  have hza : Tendsto (fun z : ℂ => z - a) (𝓝[≠] a) (𝓝 0) := by
    have : Tendsto (fun z : ℂ => z - a) (𝓝 a) (𝓝 (a - a)) := tendsto_id.sub_const a
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hCzt : Tendsto Cz (𝓝[≠] a) (𝓝 C) := by
    have := tendsto_const_nhds (x := C) |>.add (hza.smul hA1)
    rwa [zero_smul, add_zero] at this
  have hdett : Tendsto (fun z => (Cz z).det) (𝓝[≠] a) (𝓝 C.det) :=
    (continuous_id.matrix_det.tendsto C).comp hCzt
  have hdetev : ∀ᶠ z in 𝓝[≠] a, (Cz z).det ≠ 0 := hdett.eventually_ne hCdet
  set G : ℂ → Matrix n n ℂ := fun z => (Cz z)⁻¹ with hG
  have hGt : Tendsto G (𝓝[≠] a) (𝓝 C⁻¹) := by
    have hinv : ContinuousAt Inv.inv C := continuousAt_matrix_inv C (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hCdet)
    exact hinv.tendsto.comp hCzt
  -- `h(z) = (y G(z)) ⬝ (A₁(z) C⁻¹ x) → κ / s²`
  set h : ℂ → ℂ := fun z => (y ᵥ* G z) ⬝ᵥ (A1 z *ᵥ (C⁻¹ *ᵥ x)) with hh
  have hht : Tendsto h (𝓝[≠] a) (𝓝 ((y ᵥ* C⁻¹) ⬝ᵥ (A1a *ᵥ (C⁻¹ *ᵥ x)))) := by
    have hc : Continuous fun p : Matrix n n ℂ × Matrix n n ℂ =>
        (y ᵥ* p.1) ⬝ᵥ (p.2 *ᵥ (C⁻¹ *ᵥ x)) :=
      (continuous_const.matrix_vecMul continuous_fst).dotProduct
        (continuous_snd.matrix_mulVec continuous_const)
    have h2 := (hc.tendsto (C⁻¹, A1a)).comp (hGt.prodMk_nhds hA1)
    exact h2.congr fun z => rfl
  have hlim : (y ᵥ* C⁻¹) ⬝ᵥ (A1a *ᵥ (C⁻¹ *ᵥ x)) = s⁻¹ * s⁻¹ * κ := by
    rw [hyCi, hCix, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hlim] at hht
  have hlim0 : s⁻¹ * s⁻¹ * κ ≠ 0 := by simp [hyx, hκ]
  have hhev : ∀ᶠ z in 𝓝[≠] a, h z ≠ 0 := hht.eventually_ne hlim0
  -- `1 - y G(z) x = (z - a) h(z)`
  have hg : ∀ z, (Cz z).det ≠ 0 → 1 - y ⬝ᵥ (G z *ᵥ x) = (z - a) * h z := by
    intro z hz
    have hzu : IsUnit (Cz z).det := isUnit_iff_ne_zero.2 hz
    have hGC : G z - C⁻¹ = -((z - a) • (G z * A1 z * C⁻¹)) := by
      have e1 : G z - C⁻¹ = G z * (C - Cz z) * C⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hzu, Matrix.one_mul,
          Matrix.mul_assoc, mul_nonsing_inv _ hCu, Matrix.mul_one]
      rw [e1, hCz]
      simp only [sub_add_cancel_left, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    have : y ⬝ᵥ (G z *ᵥ x) = y ⬝ᵥ (C⁻¹ *ᵥ x) - (z - a) * h z := by
      have e2 : G z = C⁻¹ - (z - a) • (G z * A1 z * C⁻¹) := by
        calc G z = (G z - C⁻¹) + C⁻¹ := by abel
          _ = _ := by rw [hGC]; abel
      conv_lhs => rw [e2]
      rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hh]
      simp only [← mulVec_mulVec, dotProduct_mulVec]
    rw [this, hCix, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hyx]
    ring
  -- the inverse formula
  have hinv : ∀ z, z ≠ a → (Cz z).det ≠ 0 → h z ≠ 0 →
      (A0 + (z - a) • A1 z)⁻¹ = G z + (1 - y ⬝ᵥ (G z *ᵥ x))⁻¹ •
        vecMulVec (G z *ᵥ x) (y ᵥ* G z) := by
    intro z hza' hz hhz
    have hzu : IsUnit (Cz z).det := isUnit_iff_ne_zero.2 hz
    have hgz : 1 - y ⬝ᵥ (G z *ᵥ x) ≠ 0 := by
      rw [hg z hz]; exact mul_ne_zero (sub_ne_zero.2 hza') hhz
    apply inv_eq_right_inv
    have hA : A0 + (z - a) • A1 z = Cz z - vecMulVec x y := by simp only [hCz, hC]; abel
    rw [hA]
    set g := 1 - y ⬝ᵥ (G z *ᵥ x)
    have hCG : Cz z * G z = 1 := mul_nonsing_inv _ hzu
    rw [sub_mul, Matrix.mul_add, Matrix.mul_add, hCG, Matrix.mul_smul, Matrix.mul_smul,
      mul_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec, mulVec_mulVec, hCG, one_mulVec,
      vecMulVec_smul]
    have hc : g⁻¹ - 1 - g⁻¹ * (y ⬝ᵥ (G z *ᵥ x)) = 0 := by
      field_simp
      simp only [g]; ring
    have : (1 : Matrix n n ℂ) + g⁻¹ • vecMulVec x (y ᵥ* G z) -
        (vecMulVec x (y ᵥ* G z) + g⁻¹ • (y ⬝ᵥ (G z *ᵥ x)) • vecMulVec x (y ᵥ* G z)) =
        1 + (g⁻¹ - 1 - g⁻¹ * (y ⬝ᵥ (G z *ᵥ x))) • vecMulVec x (y ᵥ* G z) := by
      rw [sub_smul, sub_smul, one_smul, mul_smul]; abel
    rw [this, hc, zero_smul, add_zero]
  have hev : ∀ᶠ z in 𝓝[≠] a, z ≠ a ∧ (Cz z).det ≠ 0 ∧ h z ≠ 0 :=
    (eventually_mem_nhdsWithin.mono fun z hz => by simpa using hz).and (hdetev.and hhev)
  refine ⟨hev.mono fun z ⟨_, hz, hhz⟩ => ?_, ?_⟩
  · -- `det A(z) ≠ 0`
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨u, hu0, hu⟩ := exists_mulVec_eq_zero_iff.2 h0
    have hA : A0 + (z - a) • A1 z = Cz z - vecMulVec x y := by simp only [hCz, hC]; abel
    rw [hA, sub_mulVec, vecMulVec_mulVec', sub_eq_zero] at hu
    -- `u = (y ⬝ u) G x`, so `y ⬝ u (1 - y G x) = 0`
    have hzu : IsUnit (Cz z).det := isUnit_iff_ne_zero.2 hz
    have hu' : u = (y ⬝ᵥ u) • (G z *ᵥ x) := by
      have := congrArg (G z *ᵥ ·) hu
      have hGC' : G z * Cz z = 1 := nonsing_inv_mul _ hzu
      rw [mulVec_mulVec, hGC', one_mulVec, mulVec_smul] at this
      exact this
    have hgz : 1 - y ⬝ᵥ (G z *ᵥ x) ≠ 0 := by
      rw [hg z hz]; exact mul_ne_zero (sub_ne_zero.2 ‹z ≠ a›) hhz
    have : (y ⬝ᵥ u) * (1 - y ⬝ᵥ (G z *ᵥ x)) = 0 := by
      have := congrArg (y ⬝ᵥ ·) hu'
      simp only [dotProduct_smul, smul_eq_mul] at this
      linear_combination this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hu0 (by rw [hu', h1, zero_smul])
    · exact hgz h1
  · -- the limit
    have heq : ∀ᶠ z in 𝓝[≠] a, (z - a) • (A0 + (z - a) • A1 z)⁻¹ =
        (z - a) • G z + (h z)⁻¹ • vecMulVec (G z *ᵥ x) (y ᵥ* G z) := by
      filter_upwards [hev] with z ⟨hza', hz, hhz⟩
      rw [hinv z hza' hz hhz, smul_add, smul_smul, hg z hz, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hza'), one_mul]
    have ht : Tendsto (fun z => (z - a) • G z + (h z)⁻¹ • vecMulVec (G z *ᵥ x) (y ᵥ* G z))
        (𝓝[≠] a) (𝓝 ((0 : ℂ) • C⁻¹ + (s⁻¹ * s⁻¹ * κ)⁻¹ •
          vecMulVec (C⁻¹ *ᵥ x) (y ᵥ* C⁻¹))) := by
      have hc : Continuous fun M : Matrix n n ℂ => vecMulVec (M *ᵥ x) (y ᵥ* M) :=
        (continuous_id.matrix_mulVec continuous_const).matrix_vecMulVec
          (continuous_const.matrix_vecMul continuous_id)
      exact (hza.smul hGt).add (((hht.inv₀ hlim0)).smul ((hc.tendsto _).comp hGt))
    rw [zero_smul, zero_add, hCix, hyCi, vecMulVec_smul, smul_vecMulVec, smul_smul,
      smul_smul] at ht
    have hk : (s⁻¹ * s⁻¹ * κ)⁻¹ * s⁻¹ * s⁻¹ = κ⁻¹ := by field_simp
    rw [hk] at ht
    exact ht.congr' (heq.mono fun z hz => hz.symm)

end Reducible

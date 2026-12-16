import Reducible.Graph

/-!
# Perron–Frobenius theorem for irreducible Metzler matrices (Lemma 2.2)

Mathlib has no Perron–Frobenius theorem. We prove what the paper uses:

* `exists_pos_left_eigenvector`: an irreducible nonnegative real matrix has a positive left
  eigenvector (Collatz–Wielandt argument; adapted from
  https://github.com/alexisakira/bubble-necessity-lean).
* `norm_le_of_pos_left_eigenvector`: with a positive left eigenvector for `r`, every complex
  eigenvalue `μ` of a nonnegative matrix has `|μ| ≤ r`.
* `perron_frobenius`: an irreducible Metzler matrix `B` has positive left and right eigenvectors
  for the eigenvalue `ζ(B)`, and every eigenvalue has real part at most `ζ(B)` (Lemma 2.2).
* `eq_smul_of_mulVec_eq_zero`: geometric simplicity: if `B x = 0` with `x ≫ 0`, every vector in
  the null space of `B` is a multiple of `x`.
-/

open Set Filter Matrix Finset

set_option linter.unusedSectionVars false

namespace Reducible

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Eigenvalues are the `μ` with a nonzero right eigenvector. -/
lemma mem_spectrum_iff_exists_mulVec (M : Matrix n n ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ ∃ v ≠ 0, M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- Eigenvalues are the `μ` with a nonzero left eigenvector. -/
lemma mem_spectrum_iff_exists_vecMul (M : Matrix n n ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ ∃ v ≠ 0, v ᵥ* M = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_vecMul_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero, eq_comm]

lemma continuous_vecMul_apply (M : Matrix n n ℝ) (j : n) :
    Continuous fun x : n → ℝ => (x ᵥ* M) j := by
  simp only [vecMul, dotProduct]
  fun_prop

lemma continuous_vecMul (M : Matrix n n ℝ) : Continuous fun x : n → ℝ => x ᵥ* M :=
  continuous_pi fun j => continuous_vecMul_apply M j

lemma pow_nonneg_of_nonneg {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) (i j : n) :
    0 ≤ (B ^ k) i j := by
  induction k generalizing j with
  | zero => rw [pow_zero, one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (ih l) (hB l j)

lemma vecMul_nonneg {x : n → ℝ} {M : Matrix n n ℝ} (hx : ∀ i, 0 ≤ x i)
    (hM : ∀ i j, 0 ≤ M i j) (j : n) : 0 ≤ (x ᵥ* M) j :=
  sum_nonneg fun i _ => mul_nonneg (hx i) (hM i j)

/-- A nonnegative nonzero vector times a positive matrix is positive. -/
lemma vecMul_pos {x : n → ℝ} {M : Matrix n n ℝ} (hx : ∀ i, 0 ≤ x i) (i0 : n) (hi0 : 0 < x i0)
    (hM : ∀ i j, 0 < M i j) (j : n) : 0 < (x ᵥ* M) j :=
  sum_pos' (fun i _ => mul_nonneg (hx i) (hM i j).le) ⟨i0, mem_univ _, mul_pos hi0 (hM i0 j)⟩

/-- The simplex `{x ≥ 0 : ∑ x = 1}`. -/
def simplex (n : Type*) [Fintype n] : Set (n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

lemma isCompact_simplex : IsCompact (simplex n) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
  · have : simplex n = (⋂ i, {x : n → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
      ext x; simp [simplex]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro x hx i _
    exact ⟨hx.1 i, hx.2 ▸ single_le_sum (fun j _ => hx.1 j) (mem_univ i)⟩

lemma exists_pos_of_simplex {x : n → ℝ} (hx : x ∈ simplex n) : ∃ i, 0 < x i := by
  by_contra h
  push Not at h
  have : ∑ i, x i = 0 := sum_eq_zero fun i _ => le_antisymm (h i) (hx.1 i)
  rw [hx.2] at this
  exact one_ne_zero this

/-- Along a path, a power of a nonnegative matrix has a positive entry. -/
lemma exists_pow_pos_of_access {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {i j : n}
    (h : Access B i j) : ∃ k, 0 < (B ^ k) i j := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hbc ih =>
    rename_i b c _
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, mul_apply]
    exact (mul_pos hk (lt_of_le_of_ne (hB b c) (Ne.symm hbc.2))).trans_le
      (single_le_sum (f := fun l => (B ^ k) i l * B l c)
        (fun l _ => mul_nonneg (pow_nonneg_of_nonneg hB k i l) (hB l c)) (mem_univ b))

/-- For an irreducible nonnegative matrix, `∑_{k ≤ m} B^k` is positive for some `m`. -/
lemma exists_sum_pow_pos {B : Matrix n n ℝ} (hB0 : ∀ i j, 0 ≤ B i j) (hB : IsIrreducible B) :
    ∃ m : ℕ, ∀ i j, 0 < (∑ k ∈ range (m + 1), B ^ k) i j := by
  have h i j := exists_pow_pos_of_access hB0 (hB i j)
  choose k hk using h
  refine ⟨univ.sup fun p : n × n => k p.1 p.2, fun i j => ?_⟩
  rw [Matrix.sum_apply]
  have hmem : k i j ∈ range (univ.sup (fun p : n × n => k p.1 p.2) + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_sup (f := fun p : n × n => k p.1 p.2) (mem_univ (i, j))
  exact (hk i j).trans_le
    (single_le_sum (fun l _ => pow_nonneg_of_nonneg hB0 l i j) hmem)

/-- Collatz–Wielandt bound: `r y ≤ y' B` with `y > 0` forces `r ≤ ∑_{ij} B_{ij}`. -/
lemma le_sum_of_le_vecMul {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {y : n → ℝ}
    (hy : ∀ i, 0 < y i) [Nonempty n] {r : ℝ} (h : ∀ j, r * y j ≤ (y ᵥ* B) j) :
    r ≤ ∑ i, ∑ j, B i j := by
  set s := ∑ i, y i with hs
  have hspos : 0 < s := sum_pos (fun i _ => hy i) univ_nonempty
  have h1 : r * s ≤ ∑ j, (y ᵥ* B) j := by rw [hs, mul_sum]; exact sum_le_sum fun j _ => h j
  have h2 : ∑ j, (y ᵥ* B) j ≤ s * ∑ i, ∑ j, B i j := by
    simp only [vecMul, dotProduct]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (fun k _ => (hy k).le) (mem_univ i)) (sum_nonneg fun j _ => hB i j)
  nlinarith

/-- **Perron–Frobenius** (existence part): an irreducible nonnegative matrix has a positive left
eigenvector. -/
theorem exists_pos_left_eigenvector [Nonempty n] {B : Matrix n n ℝ} (hB0 : ∀ i j, 0 ≤ B i j)
    (hB : IsIrreducible B) : ∃ r : ℝ, ∃ y : n → ℝ, (∀ i, 0 < y i) ∧ y ᵥ* B = r • y := by
  obtain ⟨m, hC⟩ := exists_sum_pow_pos hB0 hB
  set C := ∑ k ∈ range (m + 1), B ^ k with hCdef
  have hCB : C * B = B * C := by
    rw [hCdef, sum_mul, mul_sum]
    exact sum_congr rfl fun k _ => by rw [← pow_succ, pow_succ']
  set K := (fun x => x ᵥ* C) '' simplex n with hKdef
  have hK : IsCompact K := isCompact_simplex.image (continuous_vecMul C)
  have hKpos : ∀ y ∈ K, ∀ j, 0 < y j := by
    rintro y ⟨x, hx, rfl⟩ j
    obtain ⟨i0, hi0⟩ := exists_pos_of_simplex hx
    exact vecMul_pos hx.1 i0 hi0 hC j
  set Mb := ∑ i, ∑ j, B i j + 1 with hMb
  have hMb0 : 0 ≤ Mb := by
    have : 0 ≤ ∑ i, ∑ j, B i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB0 i j
    linarith
  set T : Set ((n → ℝ) × ℝ) := (Prod.fst ⁻¹' K) ∩ (Prod.snd ⁻¹' Icc 0 Mb) ∩
    ⋂ j, {p | p.2 * p.1 j ≤ (p.1 ᵥ* B) j} with hTdef
  have hTc : IsClosed T :=
    ((hK.isClosed.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)).inter
      (isClosed_iInter fun j => isClosed_le (by fun_prop)
        ((continuous_vecMul_apply B j).comp continuous_fst))
  have hT : IsCompact T :=
    (hK.prod isCompact_Icc).of_isClosed_subset hTc fun p hp => ⟨hp.1.1, hp.1.2⟩
  obtain ⟨i0⟩ := ‹Nonempty n›
  set x0 : n → ℝ := fun _ => 1 / Fintype.card n with hx0
  have hx0s : x0 ∈ simplex n := ⟨fun _ => by positivity, by
    simp only [hx0, sum_const, card_univ, nsmul_eq_mul]
    field_simp⟩
  have hne : T.Nonempty := ⟨(x0 ᵥ* C, 0), ⟨⟨mem_image_of_mem _ hx0s, ⟨le_rfl, hMb0⟩⟩,
    mem_iInter.2 fun j => by
      simp only [Set.mem_ofPred_eq, zero_mul]
      exact vecMul_nonneg (fun i => (hKpos _ (mem_image_of_mem _ hx0s) i).le) hB0 j⟩⟩
  obtain ⟨⟨y, r⟩, hpT, hmax⟩ := hT.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨⟨hyK, hr0, hrM⟩, hyr⟩ := hpT
  have hyr' : ∀ j, r * y j ≤ (y ᵥ* B) j := fun j => mem_iInter.1 hyr j
  have hypos := hKpos y hyK
  refine ⟨r, y, hypos, ?_⟩
  by_contra hne'
  set w := y ᵥ* B - r • y with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hyr' j]
  obtain ⟨j0, hj0⟩ : ∃ j0, 0 < w j0 := by
    by_contra h
    push Not at h
    exact hne' (funext fun j => by
      have := le_antisymm (h j) (hw0 j)
      simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at this
      simpa using this)
  obtain ⟨x, hx, rfl⟩ := hyK
  set z := (x ᵥ* C) ᵥ* C with hz
  have hzB : ∀ j, (z ᵥ* B) j - r * z j = (w ᵥ* C) j := fun j => by
    have : z ᵥ* B - r • z = w ᵥ* C := by
      rw [hz, hw, vecMul_vecMul, hCB, ← vecMul_vecMul, sub_vecMul, smul_vecMul]
    have := congrFun this j
    simpa using this
  have hzpos : ∀ j, 0 < z j := fun j => vecMul_pos (fun i => (hypos i).le) i0 (hypos i0) hC j
  have hgain : ∀ j, 0 < (z ᵥ* B) j - r * z j := fun j => by
    rw [hzB]; exact vecMul_pos hw0 j0 hj0 hC j
  obtain ⟨j1, -, hj1⟩ := exists_min_image univ (fun j => ((z ᵥ* B) j - r * z j) / z j)
    univ_nonempty
  set δ := min 1 (((z ᵥ* B) j1 - r * z j1) / z j1) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos (hgain j1) (hzpos j1))
  have hδz : ∀ j, (r + δ) * z j ≤ (z ᵥ* B) j := fun j => by
    have h1 : δ ≤ ((z ᵥ* B) j - r * z j) / z j := (min_le_right _ _).trans (hj1 j (mem_univ _))
    rw [le_div_iff₀ (hzpos j)] at h1
    linarith
  set s := ∑ i, (x ᵥ* C) i with hs
  have hspos : 0 < s := sum_pos (fun i _ => hypos i) univ_nonempty
  have hx' : s⁻¹ • (x ᵥ* C) ∈ simplex n := ⟨fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hspos.le) (hypos i).le,
    by simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_sum, ← hs, inv_mul_cancel₀ hspos.ne']⟩
  have hz'K : s⁻¹ • z ∈ K := ⟨_, hx', by show (s⁻¹ • (x ᵥ* C)) ᵥ* C = s⁻¹ • z; rw [hz, smul_vecMul]⟩
  have hrle : r ≤ ∑ i, ∑ j, B i j := le_sum_of_le_vecMul hB0 hypos hyr'
  have hmem : (s⁻¹ • z, r + δ) ∈ T := by
    refine ⟨⟨hz'K, ⟨by linarith, ?_⟩⟩, mem_iInter.2 fun j => ?_⟩
    · rw [hMb]; linarith [min_le_left 1 (((z ᵥ* B) j1 - r * z j1) / z j1)]
    · simp only [Set.mem_ofPred_eq, smul_vecMul, Pi.smul_apply, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (hδz j) (inv_nonneg.2 hspos.le)
      linarith
  have := isMaxOn_iff.1 hmax _ hmem
  simp only at this
  linarith

/-- If a nonnegative matrix has a positive left eigenvector with eigenvalue `r`, then every
complex eigenvalue has modulus at most `r`. -/
theorem norm_le_of_pos_left_eigenvector {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {u : n → ℝ} (hu : ∀ i, 0 < u i) {r : ℝ} (heig : u ᵥ* M = r • u) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal)) : ‖μ‖ ≤ r := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_mulVec _ μ).1 hμ
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have hrow : ∀ i, ‖μ‖ * ‖v i‖ ≤ ∑ k, M i k * ‖v k‖ := fun i => by
    have := congrFun hv i
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← norm_mul, ← this]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM i k)]
  set S := ∑ i, u i * ‖v i‖ with hS
  have hSpos : 0 < S := sum_pos' (fun i _ => mul_nonneg (hu i).le (norm_nonneg _))
    ⟨i0, mem_univ _, mul_pos (hu i0) (norm_pos_iff.2 hi0)⟩
  have h1 : ‖μ‖ * S ≤ r * S := by
    calc ‖μ‖ * S = ∑ i, u i * (‖μ‖ * ‖v i‖) := by rw [hS, mul_sum]; ring_nf
      _ ≤ ∑ i, u i * ∑ k, M i k * ‖v k‖ :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hu i).le
      _ = ∑ k, (u ᵥ* M) k * ‖v k‖ := by
        simp only [vecMul, dotProduct, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
      _ = r * S := by
        rw [heig, hS, mul_sum]
        exact sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  exact le_of_mul_le_mul_right h1 hSpos

/-- A real left eigenvalue is in the spectrum. -/
lemma mem_spectrum_of_vecMul {M : Matrix n n ℝ} {u : n → ℝ} (hu : u ≠ 0) {r : ℝ}
    (heig : u ᵥ* M = r • u) : (r : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
  rw [mem_spectrum_iff_exists_vecMul]
  refine ⟨fun i => (u i : ℂ), fun h => hu (funext fun i => by
    have := congrFun h i; simpa using this), funext fun j => ?_⟩
  have := congrFun heig j
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, map_apply] at this ⊢
  rw [← Complex.ofReal_mul, ← this, Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by simp

end Reducible

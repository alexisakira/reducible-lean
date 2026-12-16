import Reducible.Blocks

/-!
# Theorem 3.1

Let `A : Ω → ℂ^{N×N}` be holomorphic, `v, w ≥ 0`, `α ∈ Ω` real, with

* (i) `A(s)` Metzler for real `s ∈ Ω`;
* (ii) `ζ(A(α)) = 0`;
* (v) `A_{γ,δ}(z) = 0` for all `z ∈ Ω` whenever `γ ⋠ δ` (classes of `A(α)`);
* (vi) `ζ(A_{γ,γ}(s))` has a positive one-sided derivative at `α` for every basic class `γ`, or
  a negative one for every basic class.

Then (a) `α` is a pole of `A(z)⁻¹` of order the length of the longest chain of classes of
`A(α)`; (b) if some positive-length chain starts in a class meeting `{v > 0}` and ends in a class
meeting `{w > 0}`, then `α` is a pole of `vᵀ A(z)⁻¹ w` of order the length of the longest such
chain; (c) otherwise `α` is a removable singularity of `vᵀ A(z)⁻¹ w`.

Compared with the paper, `Ω` need not be connected and `A` need not be somewhere nonsingular:
`A(z)` is shown to be nonsingular near `α` (`z ≠ α`).
-/

open Set Filter Matrix Finset Topology

set_option linter.unusedSectionVars false

namespace Reducible

open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

section ChainLengths

variable {M : Matrix n n ℂ}

lemma isChainFrom_of_ne_nil {l : List n} (hl : IsChain M l) (hne : l ≠ []) :
    IsChainFrom M (l.head hne) (l.getLast hne) l :=
  ⟨hl, hne, Comm.refl M _, Comm.refl M _⟩

lemma bddAbove_chainLength :
    BddAbove {d | ∃ l, IsChain M l ∧ chainLength M l = d} :=
  ⟨Fintype.card n, by
    rintro _ ⟨l, hl, rfl⟩
    exact List.countP_le_length.trans hl.length_le⟩

lemma bddAbove_chainLengthHits (v w : n → ℝ) :
    BddAbove {d | ∃ l, IsChain M l ∧ ChainHits M v w l ∧ chainLength M l = d} :=
  ⟨Fintype.card n, by
    rintro _ ⟨l, hl, -, rfl⟩
    exact List.countP_le_length.trans hl.length_le⟩

lemma chainMax_le_maxChainLength {m k : n} (h : Access M m k) :
    chainMax M (IsBasic M) m k ≤ maxChainLength M := by
  obtain ⟨l, hl, hl'⟩ := exists_chainMax (p := IsBasic M) h
  rw [← hl']
  exact le_csSup bddAbove_chainLength ⟨l, hl.1, rfl⟩

lemma one_le_maxChainLength [Nonempty n] : 1 ≤ maxChainLength M := by
  obtain ⟨i, hi⟩ := exists_isBasic M
  have : chainLength M [i] = 1 := by simp [chainLength, hi]
  exact this ▸ le_csSup bddAbove_chainLength ⟨[i], List.isChain_singleton i, rfl⟩

lemma exists_chainMax_eq_maxChainLength [Nonempty n] :
    ∃ m k, Access M m k ∧ chainMax M (IsBasic M) m k = maxChainLength M := by
  obtain ⟨l, hl, hl'⟩ := Nat.sSup_mem (s := {d | ∃ l, IsChain M l ∧ chainLength M l = d})
    ⟨0, [], List.isChain_nil, rfl⟩ bddAbove_chainLength
  have hne : l ≠ [] := by
    rintro rfl
    have := one_le_maxChainLength (M := M)
    unfold maxChainLength at this
    rw [← hl'] at this
    simp [chainLength] at this
  have hc := isChainFrom_of_ne_nil hl hne
  refine ⟨_, _, hc.access, le_antisymm (chainMax_le_maxChainLength hc.access) ?_⟩
  unfold maxChainLength
  rw [← hl']
  exact le_chainMax hc

lemma chainMax_le_maxChainLengthHits {v w : n → ℝ} {m k : n} (h : Access M m k)
    (hv : 0 < v m) (hw : 0 < w k) :
    chainMax M (IsBasic M) m k ≤ maxChainLengthHits M v w := by
  obtain ⟨l, ⟨hc, hne, h1, h2⟩, hl'⟩ := exists_chainMax (p := IsBasic M) h
  rw [← hl']
  exact le_csSup (bddAbove_chainLengthHits v w)
    ⟨l, hc, ⟨hne, ⟨m, h1.symm, hv⟩, ⟨k, h2, hw⟩⟩, rfl⟩

lemma exists_chainMax_eq_maxChainLengthHits {v w : n → ℝ}
    (hpos : ∃ l, IsChain M l ∧ ChainHits M v w l ∧ 0 < chainLength M l) :
    1 ≤ maxChainLengthHits M v w ∧ ∃ m k, Access M m k ∧ 0 < v m ∧ 0 < w k ∧
      chainMax M (IsBasic M) m k = maxChainLengthHits M v w := by
  obtain ⟨l0, hl0, hh0, hpos0⟩ := hpos
  have h1 : 1 ≤ maxChainLengthHits M v w :=
    Nat.one_le_iff_ne_zero.2 fun h => by
      have := le_csSup (bddAbove_chainLengthHits (M := M) v w) ⟨l0, hl0, hh0, rfl⟩
      unfold maxChainLengthHits at h
      omega
  obtain ⟨l, hl, ⟨hne, ⟨m, hm, hv⟩, ⟨k, hk, hw⟩⟩, hl'⟩ :=
    Nat.sSup_mem (s := {d | ∃ l, IsChain M l ∧ ChainHits M v w l ∧ chainLength M l = d})
      ⟨_, l0, hl0, hh0, rfl⟩ (bddAbove_chainLengthHits v w)
  have hc : IsChainFrom M m k l := ⟨hl, hne, hm.symm, hk⟩
  refine ⟨h1, m, k, hc.access, hv, hw,
    le_antisymm (chainMax_le_maxChainLengthHits hc.access hv hw) ?_⟩
  unfold maxChainLengthHits
  rw [← hl']
  exact le_chainMax hc

lemma chainMax_eq_zero_of_not_hits {v w : n → ℝ}
    (hno : ¬∃ l, IsChain M l ∧ ChainHits M v w l ∧ 0 < chainLength M l) {m k : n}
    (h : Access M m k) (hv : 0 < v m) (hw : 0 < w k) : chainMax M (IsBasic M) m k = 0 := by
  obtain ⟨l, ⟨hc, hne, h1, h2⟩, hl'⟩ := exists_chainMax (p := IsBasic M) h
  by_contra h0
  exact hno ⟨l, hc, ⟨hne, ⟨m, h1.symm, hv⟩, ⟨k, h2, hw⟩⟩, by
    unfold chainLength; rw [hl']; omega⟩

end ChainLengths

/-- Raising the power: if `(z - a)^d f(z) → L` and `d ≤ D`, then
`(z - a)^D f(z) → [d = D] L`. -/
lemma tendsto_pow_mul_of_le {a : ℂ} {f : ℂ → ℂ} {d D : ℕ} {L : ℂ} (hdD : d ≤ D)
    (h : Tendsto (fun z => (z - a) ^ d * f z) (𝓝[≠] a) (𝓝 L)) :
    Tendsto (fun z => (z - a) ^ D * f z) (𝓝[≠] a) (𝓝 (if d = D then L else 0)) := by
  have h1 := (tendsto_pow_sub (a := a) (D - d)).mul h
  have he : (D - d = 0) ↔ d = D := by omega
  refine (h1.congr fun z => ?_).trans ?_
  · rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hdD]
  · by_cases hd : d = D <;> simp [hd, he]

lemma vecMul_inv_mulVec_eq_sum (N : Matrix n n ℂ) (v w : n → ℝ) :
    (fun i => (v i : ℂ)) ⬝ᵥ (N *ᵥ fun i => (w i : ℂ)) =
      ∑ m, ∑ k, ((v m * w k : ℝ) : ℂ) * N m k := by
  simp only [dotProduct, mulVec, mul_sum, Complex.ofReal_mul]
  refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring

/-- **Theorem 3.1.** -/
theorem theorem_3_1 [Nonempty n] {Ω : Set ℂ} (hΩ : IsOpen Ω) {A : ℂ → Matrix n n ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) Ω) (v w : n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) {α : ℝ} (hα : (α : ℂ) ∈ Ω)
    (hMetz : ∀ s : ℝ, (s : ℂ) ∈ Ω → IsMetzler (A s))
    (hzero : specAbs (A α) = 0)
    (hclasses : ∀ i j, ¬Access (A α) i j → ∀ z ∈ Ω, A z i j = 0)
    (hbasic :
      (∀ i, IsBasic (A α) i → ∃ c > 0,
        HasDerivWithinAt (fun s : ℝ => specAbs (blockOf (A s) (classSet (A α) i))) c (Ici α) α ∨
        HasDerivWithinAt (fun s : ℝ => specAbs (blockOf (A s) (classSet (A α) i))) c (Iic α) α) ∨
      (∀ i, IsBasic (A α) i → ∃ c < 0,
        HasDerivWithinAt (fun s : ℝ => specAbs (blockOf (A s) (classSet (A α) i))) c (Ici α) α ∨
        HasDerivWithinAt (fun s : ℝ => specAbs (blockOf (A s) (classSet (A α) i))) c (Iic α) α)) :
    ((∀ᶠ z in 𝓝[≠] (α : ℂ), IsUnit (A z).det) ∧
      IsPoleOfOrder (fun z => (A z)⁻¹) α (maxChainLength (A α))) ∧
    ((∃ l, IsChain (A α) l ∧ ChainHits (A α) v w l ∧ 0 < chainLength (A α) l) →
      IsPoleOfOrder (fun z => (fun i => (v i : ℂ)) ⬝ᵥ ((A z)⁻¹ *ᵥ fun i => (w i : ℂ))) α
        (maxChainLengthHits (A α) v w)) ∧
    ((¬∃ l, IsChain (A α) l ∧ ChainHits (A α) v w l ∧ 0 < chainLength (A α) l) →
      HasRemovableSingAt (fun z => (fun i => (v i : ℂ)) ⬝ᵥ ((A z)⁻¹ *ᵥ fun i => (w i : ℂ))) α) := by
  set M := A α with hM
  -- the sign `η`
  obtain ⟨η, hη, hbasic'⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∀ i, IsBasic M i → ∃ c, 0 < η * c ∧
      (HasDerivWithinAt (fun s : ℝ => specAbs (blockOf (A s) (classSet M i))) c (Ici α) α ∨
       HasDerivWithinAt (fun s : ℝ => specAbs (blockOf (A s) (classSet M i))) c (Iic α) α) := by
    rcases hbasic with h | h
    · exact ⟨1, Or.inl rfl, fun i hi => (h i hi).imp fun c hc => ⟨by linarith [hc.1], hc.2⟩⟩
    · exact ⟨-1, Or.inr rfl, fun i hi => (h i hi).imp fun c hc => ⟨by linarith [hc.1], hc.2⟩⟩
  have hΩev : ∀ᶠ z in 𝓝[≠] (α : ℂ), z ∈ Ω :=
    (hΩ.mem_nhds hα) |> fun h => nhdsWithin_le_nhds h
  have hblocks := block_hyp hΩ hA hα hMetz hzero hη hbasic'
  -- `A(z)` is nonsingular near `α`
  have hinv : ∀ᶠ z in 𝓝[≠] (α : ℂ), IsUnit (A z).det := by
    have hall : ∀ᶠ z in 𝓝[≠] (α : ℂ), ∀ i, IsUnit (blockOf (A z) (classSet M i)).det :=
      eventually_all.2 fun i => (hblocks i).1
    filter_upwards [hall, hΩev] with z hz hzΩ
    have hbt : BlockTriangular (A z) (classKey M) := by
      intro i j hij
      exact hclasses i j (fun h => (classKey_le_of_access h).not_gt hij) z hzΩ
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨i, hi⟩ := (det_eq_zero_iff_classBlock hbt).1 h0
    exact (hz i).ne_zero hi
  have H : CoreHyp A α (IsBasic M) η :=
    { metz := hMetz α hα
      zero := fun i j hij => hΩev.mono fun z hz => hclasses i j hij z hz
      lim := fun i j => (((hA i j).continuousOn.continuousAt (hΩ.mem_nhds hα)).tendsto).mono_left
        nhdsWithin_le_nhds
      inv := hinv
      block_inv := fun i => (hblocks i).1
      block_lim := fun i => (hblocks i).2
      pinv := classInv_isBasic M }
  have hcore := core H
  choose L hL using hcore
  have hLne : ∀ m k, Access M m k → L m k ≠ 0 := fun m k h h0 => by
    have := (hL m k).2.1 h; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  refine ⟨⟨hinv, one_le_maxChainLength, ?_⟩, fun hpos => ?_, fun hno => ?_⟩
  · ---------------- (a)
    set Lmat : Matrix n n ℂ := fun m k => if Access M m k then
      (if chainMax M (IsBasic M) m k = maxChainLength M then (L m k : ℂ) else 0) else 0
    obtain ⟨m0, k0, hmk0, hd0⟩ := exists_chainMax_eq_maxChainLength (M := M)
    refine ⟨Lmat, fun h0 => ?_, tendsto_matrix_iff.2 fun m k => ?_⟩
    · have := congrFun (congrFun h0 m0) k0
      simp only [Lmat, hmk0, ite_true, hd0, Matrix.zero_apply] at this
      exact hLne m0 k0 hmk0 (by exact_mod_cast this)
    · simp only [Matrix.smul_apply, smul_eq_mul]
      by_cases hmk : Access M m k
      · simp only [Lmat, hmk, ite_true]
        exact tendsto_pow_mul_of_le (chainMax_le_maxChainLength hmk) (hL m k).1
      · simp only [Lmat, hmk, ite_false]
        refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
        filter_upwards [(hL m k).2.2 hmk] with z hz
        rw [hz, mul_zero]
  · ---------------- (b)
    obtain ⟨hD1, m0, k0, hmk0, hv0, hw0, hd0⟩ := exists_chainMax_eq_maxChainLengthHits hpos
    set T : n → n → ℝ := fun m k => if 0 < v m ∧ 0 < w k ∧ Access M m k ∧
      chainMax M (IsBasic M) m k = maxChainLengthHits M v w then v m * w k * L m k else 0
    have hterm : ∀ m k, Tendsto (fun z => (z - α) ^ maxChainLengthHits M v w * (((v m * w k : ℝ) : ℂ) * (A z)⁻¹ m k))
        (𝓝[≠] (α : ℂ)) (𝓝 (T m k : ℂ)) := by
      intro m k
      by_cases hvw : 0 < v m ∧ 0 < w k
      · by_cases hmk : Access M m k
        · have h1 := (tendsto_pow_mul_of_le (chainMax_le_maxChainLengthHits hmk hvw.1 hvw.2)
            (hL m k).1).const_mul ((v m * w k : ℝ) : ℂ)
          refine (h1.congr fun z => by ring).trans ?_
          by_cases hdm : chainMax M (IsBasic M) m k = maxChainLengthHits M v w
          · simp [T, hvw, hmk, hdm]
          · simp [T, hvw, hmk, hdm]
        · have : T m k = 0 := by simp [T, hmk]
          rw [this]
          refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_ |>.trans (by simp)
          filter_upwards [(hL m k).2.2 hmk] with z hz
          rw [hz, mul_zero, mul_zero]
      · have h0 : v m * w k = 0 := by
          by_contra h
          exact hvw ⟨lt_of_le_of_ne (hv m) fun h' => h (by rw [← h', zero_mul]),
            lt_of_le_of_ne (hw k) fun h' => h (by rw [← h', mul_zero])⟩
        have : T m k = 0 := by
          simp only [T]; rw [if_neg (fun h => hvw ⟨h.1, h.2.1⟩)]
        rw [this, h0]
        simp
    refine ⟨hD1, (∑ m, ∑ k, T m k : ℝ), ?_, ?_⟩
    · -- the limit is nonzero
      have hneg : (-η) ^ maxChainLengthHits M v w * ∑ m, ∑ k, T m k < 0 := by
        rw [mul_sum]
        have hT : ∀ m k, (-η) ^ maxChainLengthHits M v w * T m k ≤ 0 := fun m k => by
          simp only [T]
          split_ifs with h
          · have := (hL m k).2.1 h.2.2.1
            rw [h.2.2.2] at this
            have hvw : 0 < v m * w k := mul_pos h.1 h.2.1
            nlinarith
          · simp
        refine sum_neg_of_nonpos_of_exists (fun m _ => ?_) ⟨m0, mem_univ _, ?_⟩
        · rw [mul_sum]; exact sum_nonpos fun k _ => hT m k
        · rw [mul_sum]
          refine sum_neg_of_nonpos_of_exists (fun k _ => hT m0 k) ⟨k0, mem_univ _, ?_⟩
          simp only [T, hv0, hw0, hmk0, true_and]
          rw [if_pos hd0]
          have := (hL m0 k0).2.1 hmk0
          rw [hd0] at this
          have hvw : 0 < v m0 * w k0 := mul_pos hv0 hw0
          nlinarith
      intro h0
      have : (∑ m, ∑ k, T m k : ℝ) = 0 := by exact_mod_cast h0
      rw [this, mul_zero] at hneg
      exact lt_irrefl 0 hneg
    · have h1 := tendsto_finsetSum (univ : Finset n) fun m _ =>
        tendsto_finsetSum (univ : Finset n) fun k _ => hterm m k
      push_cast
      refine h1.congr fun z => ?_
      simp only [smul_eq_mul, vecMul_inv_mulVec_eq_sum, mul_sum]
  · ---------------- (c)
    set T : n → n → ℝ := fun m k => if Access M m k then v m * w k * L m k else 0
    have hterm : ∀ m k, Tendsto (fun z => ((v m * w k : ℝ) : ℂ) * (A z)⁻¹ m k)
        (𝓝[≠] (α : ℂ)) (𝓝 (T m k : ℂ)) := by
      intro m k
      by_cases hvw : 0 < v m ∧ 0 < w k
      · by_cases hmk : Access M m k
        · have h0 := chainMax_eq_zero_of_not_hits hno hmk hvw.1 hvw.2
          have h1 := (hL m k).1
          rw [h0] at h1
          simp only [pow_zero, one_mul] at h1
          simpa [T, hmk] using h1.const_mul ((v m * w k : ℝ) : ℂ)
        · simp only [T, hmk, ite_false, Complex.ofReal_zero]
          refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
          filter_upwards [(hL m k).2.2 hmk] with z hz
          rw [hz, mul_zero]
      · have h0 : v m * w k = 0 := by
          by_contra h
          exact hvw ⟨lt_of_le_of_ne (hv m) fun h' => h (by rw [← h', zero_mul]),
            lt_of_le_of_ne (hw k) fun h' => h (by rw [← h', mul_zero])⟩
        have : T m k = 0 := by
          simp only [T]; split_ifs <;> simp [h0]
        rw [this, h0]
        simpa using tendsto_const_nhds (x := (0 : ℂ))
    refine ⟨_, (tendsto_finsetSum (univ : Finset n) fun m _ =>
      tendsto_finsetSum (univ : Finset n) fun k _ => hterm m k).congr fun z => ?_⟩
    rw [vecMul_inv_mulVec_eq_sum]

end Reducible

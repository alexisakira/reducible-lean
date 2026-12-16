import Reducible.Chains

/-!
# The core of the proof of Theorem 3.1

We determine the order of the pole at `a` of each entry `(A(z)⁻¹)_{m,k}`, by induction along the
classes. Write `B(z) = A(z)⁻¹`, `γ = γ_m` and `S` for its vertex set. The row block `S` of
`A(z) B(z) = I` gives

  `B_{S,k}(z) = A_{S,S}(z)⁻¹ (e_k - ∑_{c ∉ S} A_{S,c}(z) B_{c,k}(z))`,

and `A_{S,c} ≠ 0` only for classes `γ_c ≻ γ`, which are handled by induction. The diagonal blocks
are handled by the hypotheses `CoreHyp.block_lim`: `(z - a)^{β} A_{S,S}(z)⁻¹ → G` with
`(-η)^β G ≪ 0`, where `β = 1` for a basic class (a simple pole, Proposition 2.1) and `β = 0`
otherwise (Lemma 3.2). This replaces the explicit formula of Lemma 3.3 for the blocks of the
inverse.

`core`: `(z - a)^{d} B_{m,k}(z) → L` with `(-η)^d L < 0`, where `d` is the length of the
longest chain from `γ_m` to `γ_k`, if `m` has access to `k`; otherwise `B_{m,k} = 0` near `a`.
-/

open Set Filter Matrix Finset Topology

set_option linter.unusedSectionVars false

namespace Reducible

open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The number of vertices to which `m` has access. -/
noncomputable def descCount {R : Type*} [Zero R] (M : Matrix n n R) (m : n) : ℕ :=
  (univ.filter (Access M m)).card

lemma descCount_lt {R : Type*} [Zero R] {M : Matrix n n R} {m c : n} (h : StrictAccess M m c) :
    descCount M c < descCount M m := by
  unfold descCount
  refine card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact h.1.trans hj
  · have : m ∈ univ.filter (Access M c) := hsub (by simp [Access.refl])
    exact h.2 (Finset.mem_filter.1 this).2

/-- The row block formula for the inverse. -/
lemma inv_apply_eq_sum (N : Matrix n n ℂ) (S : Set n) (hN : IsUnit N.det)
    (hS : IsUnit (blockOf N S).det) {m : n} (hm : m ∈ S) (k : n) :
    N⁻¹ m k = ∑ x : S, (blockOf N S)⁻¹ ⟨m, hm⟩ x *
      ((if (x : n) = k then 1 else 0) - ∑ c : {c // c ∉ S}, N x c * N⁻¹ c k) := by
  set v : S → ℂ := fun x => N⁻¹ x k
  set r : S → ℂ := fun x => (if (x : n) = k then 1 else 0) - ∑ c : {c // c ∉ S}, N x c * N⁻¹ c k
  have hv : blockOf N S *ᵥ v = r := by
    ext x
    have h1 : (N * N⁻¹) x k = if (x : n) = k then 1 else 0 := by
      rw [mul_nonsing_inv _ hN, one_apply]
    rw [mul_apply, ← Fintype.sum_subtype_add_sum_subtype (· ∈ S)] at h1
    simp only [r, ← h1, mulVec, dotProduct, blockOf, submatrix_apply, v]
    ring_nf
  have : v = (blockOf N S)⁻¹ *ᵥ r := by
    rw [← hv, mulVec_mulVec, nonsing_inv_mul _ hS, one_mulVec]
  have := congrFun this ⟨m, hm⟩
  simp only [v] at this
  rw [this]
  rfl

/-- The hypotheses of the core induction. -/
structure CoreHyp (A : ℂ → Matrix n n ℂ) (a : ℂ) (p : n → Prop) (η : ℝ) : Prop where
  metz : IsMetzler (A a)
  zero : ∀ i j, ¬Access (A a) i j → ∀ᶠ z in 𝓝[≠] a, A z i j = 0
  lim : ∀ i j, Tendsto (fun z => A z i j) (𝓝[≠] a) (𝓝 (A a i j))
  inv : ∀ᶠ z in 𝓝[≠] a, IsUnit (A z).det
  block_inv : ∀ i, ∀ᶠ z in 𝓝[≠] a, IsUnit (blockOf (A z) (classSet (A a) i)).det
  block_lim : ∀ i, ∃ G : Matrix (classSet (A a) i) (classSet (A a) i) ℝ,
    Tendsto (fun z => (z - a) ^ (if p i then 1 else 0) • (blockOf (A z) (classSet (A a) i))⁻¹)
      (𝓝[≠] a) (𝓝 (G.map Complex.ofReal)) ∧
    ∀ x y, (-η) ^ (if p i then 1 else 0) * G x y < 0
  pinv : ClassInv (A a) p

lemma tendsto_pow_sub {a : ℂ} (e : ℕ) :
    Tendsto (fun z : ℂ => (z - a) ^ e) (𝓝[≠] a) (𝓝 (if e = 0 then 1 else 0)) := by
  have h : Tendsto (fun z : ℂ => (z - a) ^ e) (𝓝 a) (𝓝 ((a - a) ^ e)) :=
    ((continuous_id.sub continuous_const).pow e).tendsto a
  rw [sub_self, zero_pow_eq] at h
  have := h.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  by_cases he : e = 0
  · simpa [he] using this
  · simp [he] at this ⊢; exact this

lemma sum_neg_of_nonpos_of_exists {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, f i ≤ 0) (h' : ∃ i ∈ s, f i < 0) : ∑ i ∈ s, f i < 0 := by
  have : 0 < ∑ i ∈ s, -f i :=
    sum_pos' (fun i hi => neg_nonneg.2 (h i hi)) (h'.imp fun i hi => ⟨hi.1, neg_pos.2 hi.2⟩)
  rw [sum_neg_distrib] at this
  linarith

/-- **Core of Theorem 3.1.** -/
theorem core {A : ℂ → Matrix n n ℂ} {a : ℂ} {p : n → Prop} {η : ℝ} (H : CoreHyp A a p η)
    (m k : n) :
    ∃ L : ℝ, Tendsto (fun z => (z - a) ^ chainMax (A a) p m k * (A z)⁻¹ m k) (𝓝[≠] a)
        (𝓝 (L : ℂ)) ∧
      (Access (A a) m k → (-η) ^ chainMax (A a) p m k * L < 0) ∧
      (¬Access (A a) m k → ∀ᶠ z in 𝓝[≠] a, (A z)⁻¹ m k = 0) := by
  set M := A a with hM
  induction hN : descCount M m using Nat.strong_induction_on generalizing m k with
  | _ N ih =>
  have IH : ∀ c, StrictAccess M m c → ∀ k, ∃ L : ℝ,
      Tendsto (fun z => (z - a) ^ chainMax M p c k * (A z)⁻¹ c k) (𝓝[≠] a) (𝓝 (L : ℂ)) ∧
      (Access M c k → (-η) ^ chainMax M p c k * L < 0) ∧
      (¬Access M c k → ∀ᶠ z in 𝓝[≠] a, (A z)⁻¹ c k = 0) :=
    fun c hc k => ih _ (hN ▸ descCount_lt hc) c k rfl
  set S := classSet M m with hS
  have hmS : m ∈ S := mem_classSet_self M m
  set β : ℕ := if p m then 1 else 0 with hβ
  obtain ⟨G, hG, hGsign⟩ := H.block_lim m
  -- facts about indices outside `S`
  have hout : ∀ x : S, ∀ c : {c // c ∉ S}, Access M x c → StrictAccess M m c := by
    intro x c hxc
    have hmc : Access M m c := (x.2 : Comm M m x).1.trans hxc
    exact ⟨hmc, fun h => c.2 ⟨hmc, h⟩⟩
  -- the row formula holds eventually
  have hrow : ∀ᶠ z in 𝓝[≠] a, (A z)⁻¹ m k = ∑ x : S, (blockOf (A z) S)⁻¹ ⟨m, hmS⟩ x *
      ((if (x : n) = k then 1 else 0) - ∑ c : {c // c ∉ S}, A z x c * (A z)⁻¹ c k) := by
    filter_upwards [H.inv, H.block_inv m] with z h1 h2
    exact inv_apply_eq_sum (A z) S h1 h2 hmS k
  -- terms that vanish: no access from `x` to `c`, or from `c` to `k`
  have hvan : ∀ x : S, ∀ c : {c // c ∉ S}, (¬Access M x c ∨ ¬Access M c k) →
      ∀ᶠ z in 𝓝[≠] a, A z x c * (A z)⁻¹ c k = 0 := by
    intro x c h
    by_cases hxc : Access M x c
    · have hck : ¬Access M c k := h.resolve_left (not_not.2 hxc)
      obtain ⟨_, -, -, h0⟩ := IH c (hout x c hxc) k
      exact (h0 hck).mono fun z hz => by rw [hz, mul_zero]
    · exact (H.zero x c hxc).mono fun z hz => by rw [hz, zero_mul]
  by_cases hmk : Access M m k
  · by_cases hkm : Access M k m
    · ---------------- Case: `k` in the class of `m`
      have hk : Comm M m k := ⟨hmk, hkm⟩
      have hkS : k ∈ S := hk
      have hd : chainMax M p m k = β := chainMax_of_comm H.pinv hk
      have hev : ∀ᶠ z in 𝓝[≠] a, (A z)⁻¹ m k = (blockOf (A z) S)⁻¹ ⟨m, hmS⟩ ⟨k, hkS⟩ := by
        have hall : ∀ᶠ z in 𝓝[≠] a, ∀ x : S, ∀ c : {c // c ∉ S},
            A z x c * (A z)⁻¹ c k = 0 :=
          eventually_all.2 fun x => eventually_all.2 fun c => hvan x c (by
            by_cases hxc : Access M x c
            · exact Or.inr fun hck => c.2 ⟨(x.2 : Comm M m x).1.trans hxc, hck.trans hkm⟩
            · exact Or.inl hxc)
        filter_upwards [hrow, hall] with z h1 h2
        rw [h1]
        simp only [h2, sum_const_zero, sub_zero, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (⟨k, hkS⟩ : S)]
        · simp
        · intro x _ hx
          have : (x : n) ≠ k := fun h => hx (Subtype.ext h)
          simp [this]
        · simp
      refine ⟨G ⟨m, hmS⟩ ⟨k, hkS⟩, ?_, fun _ => by rw [hd]; exact hGsign _ _,
        fun h => absurd hmk h⟩
      rw [hd]
      have h1 : Tendsto (fun z => ((z - a) ^ β • (blockOf (A z) S)⁻¹) ⟨m, hmS⟩ ⟨k, hkS⟩)
          (𝓝[≠] a) (𝓝 ((G.map Complex.ofReal) ⟨m, hmS⟩ ⟨k, hkS⟩)) :=
        (tendsto_matrix_iff.1 hG) _ _
      refine (h1.congr' ?_).trans (by simp)
      filter_upwards [hev] with z hz
      rw [hz]; simp [smul_eq_mul]
    · ---------------- Case: `γ_m ≺ γ_k`
      have hnc : ¬Comm M m k := fun h => hkm h.2
      obtain ⟨a0, b0, ha0, hab0, hb0, hb0k, hd⟩ := exists_edge_chainMax H.pinv hmk hnc
      replace hd : chainMax M p m k = β + chainMax M p b0 k := hd
      set d' := chainMax M p b0 k with hd'
      have hreal : ∀ i j, A a i j = ((A a i j).re : ℂ) := fun i j => by
        apply Complex.ext <;> simp [H.metz.1 i j]
      -- limits of the terms `(z - a)^{d'} A_{x,c}(z) B_{c,k}(z)`
      have hterm : ∀ x : S, ∀ c : {c // c ∉ S}, ∃ ℓ : ℝ,
          Tendsto (fun z => (z - a) ^ d' * (A z x c * (A z)⁻¹ c k)) (𝓝[≠] a) (𝓝 (ℓ : ℂ)) ∧
          (-η) ^ d' * ℓ ≤ 0 ∧ ((x : n) = a0 → (c : n) = b0 → (-η) ^ d' * ℓ < 0) := by
        intro x c
        have hxc0 : (x : n) ≠ c := fun h => c.2 (h ▸ x.2)
        have hpos : 0 ≤ (A a x c).re := H.metz.2 x c hxc0
        by_cases hacc : Access M x c ∧ Access M c k
        · obtain ⟨L, hL, hLs, -⟩ := IH c (hout x c hacc.1) k
          have hle : chainMax M p c k ≤ d' := by
            have := chainMax_cons_le (p := p) (hout x c hacc.1) hacc.2
            omega
          have hLneg := hLs hacc.2
          by_cases he : chainMax M p c k = d'
          · refine ⟨(A a x c).re * L, ?_, ?_, fun _ _ => ?_⟩
            · have h1 := (H.lim x c).mul hL
              rw [he] at h1
              refine h1.congr (fun z => by ring) |>.trans ?_
              rw [hreal x c]; push_cast; rfl
            · rw [he] at hLneg
              nlinarith
            · rw [he] at hLneg
              have hne : A a x c ≠ 0 := by
                have : Edge M x c := by
                  rename_i hx hc
                  rw [hx, hc]; exact hab0
                exact this.2
              have hre : (A a x c).re ≠ 0 := fun h => hne (by rw [hreal x c, h]; simp)
              have : 0 < (A a x c).re := lt_of_le_of_ne hpos (Ne.symm hre)
              nlinarith
          · refine ⟨0, ?_, by simp, fun hx hc => absurd (by rw [hc]) he⟩
            have hlt : 0 < d' - chainMax M p c k := by omega
            have h1 := ((tendsto_pow_sub (a := a) (d' - chainMax M p c k)).mul
              (H.lim x c)).mul hL
            simp only [hlt.ne', ite_false, zero_mul] at h1
            refine (h1.congr fun z => ?_) |>.trans (by simp)
            have hsplit : (z - a) ^ d' = (z - a) ^ (d' - chainMax M p c k) *
                (z - a) ^ chainMax M p c k := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            rw [hsplit]
            ring
        · refine ⟨0, ?_, by simp, fun hx hc => absurd ⟨?_, ?_⟩ hacc⟩
          · have h0 := hvan x c (by tauto)
            refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_ |>.trans (by simp)
            filter_upwards [h0] with z hz
            rw [hz, mul_zero]
          · rw [hx, hc]; exact Access.of_edge hab0
          · rw [hc]; exact hb0k
      choose ℓ hℓ using hterm
      set ρ : S → ℝ := fun x => -∑ c, ℓ x c
      have hr : ∀ x : S, Tendsto (fun z => (z - a) ^ d' *
          ((if (x : n) = k then 1 else 0) - ∑ c : {c // c ∉ S}, A z x c * (A z)⁻¹ c k))
          (𝓝[≠] a) (𝓝 (ρ x : ℂ)) := by
        intro x
        have hxk : (x : n) ≠ k := fun h => hnc (h ▸ (x.2 : Comm M m x))
        have := (tendsto_finsetSum (univ : Finset {c // c ∉ S})
          fun c _ => (hℓ x c).1).neg
        simp only [ρ, Complex.ofReal_neg, Complex.ofReal_sum]
        refine this.congr fun z => ?_
        simp [hxk, mul_sum]
      -- the limit
      set L : ℝ := ∑ x : S, G ⟨m, hmS⟩ x * ρ x
      refine ⟨L, ?_, fun _ => ?_, fun h => absurd hmk h⟩
      · have h1 : Tendsto (fun z => ∑ x : S, ((z - a) ^ β • (blockOf (A z) S)⁻¹) ⟨m, hmS⟩ x *
            ((z - a) ^ d' * ((if (x : n) = k then 1 else 0) -
              ∑ c : {c // c ∉ S}, A z x c * (A z)⁻¹ c k))) (𝓝[≠] a) (𝓝 (L : ℂ)) := by
          simp only [L, Complex.ofReal_sum, Complex.ofReal_mul]
          exact tendsto_finsetSum _ fun x _ =>
            ((tendsto_matrix_iff.1 hG) _ _).mul (hr x) |>.trans (by simp)
        refine h1.congr' ?_
        filter_upwards [hrow] with z hz
        rw [hz, hd, pow_add, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul]
        ring
      · -- the sign
        have hρ : ∀ x, 0 ≤ (-η) ^ d' * ρ x := fun x => by
          simp only [ρ, mul_neg, mul_sum, neg_nonneg]
          exact sum_nonpos fun c _ => (hℓ x c).2.1
        have hρ0 : 0 < (-η) ^ d' * ρ ⟨a0, ha0⟩ := by
          simp only [ρ, mul_neg, mul_sum, neg_pos]
          refine sum_neg_of_nonpos_of_exists ?_ ?_
          · exact fun c _ => (hℓ _ c).2.1
          · exact ⟨⟨b0, hb0⟩, mem_univ _, (hℓ _ _).2.2 rfl rfl⟩
        rw [hd, pow_add]
        have : (-η) ^ β * (-η) ^ d' * L =
            ∑ x : S, ((-η) ^ β * G ⟨m, hmS⟩ x) * ((-η) ^ d' * ρ x) := by
          simp only [L, mul_sum]; refine sum_congr rfl fun x _ => by ring
        rw [this]
        refine sum_neg_of_nonpos_of_exists (fun x _ => ?_) ⟨⟨a0, ha0⟩, mem_univ _, ?_⟩
        · exact mul_nonpos_of_nonpos_of_nonneg (hGsign _ _).le (hρ x)
        · exact mul_neg_of_neg_of_pos (hGsign _ _) hρ0
  · ---------------- Case: no access
    have hev : ∀ᶠ z in 𝓝[≠] a, (A z)⁻¹ m k = 0 := by
      have hall : ∀ᶠ z in 𝓝[≠] a, ∀ x : S, ∀ c : {c // c ∉ S},
          A z x c * (A z)⁻¹ c k = 0 :=
        eventually_all.2 fun x => eventually_all.2 fun c => hvan x c (by
          by_cases hxc : Access M x c
          · exact Or.inr fun hck => hmk (((x.2 : Comm M m x).1.trans hxc).trans hck)
          · exact Or.inl hxc)
      filter_upwards [hrow, hall] with z h1 h2
      rw [h1]
      refine sum_eq_zero fun x _ => ?_
      have hxk : (x : n) ≠ k := fun h => hmk (h ▸ (x.2 : Comm M m x).1)
      simp [h2, hxk]
    refine ⟨0, ?_, fun h => absurd h hmk, fun _ => hev⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with z hz
    simp [hz]

end Reducible

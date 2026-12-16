import Reducible.Core

/-!
# The diagonal blocks in Theorem 3.1

Under the hypotheses of Theorem 3.1, the diagonal blocks `A_{γ,γ}(z)` satisfy the hypotheses
`CoreHyp.block_inv` and `CoreHyp.block_lim` of the core induction: for a basic class `γ`,
Proposition 2.1 gives a simple pole with a residue of sign `η`; for a nonbasic class, Lemma 3.2
gives `A_{γ,γ}(α)⁻¹ ≪ 0`.
-/

open Set Filter Matrix Finset Topology

set_option linter.unusedSectionVars false

namespace Reducible

open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A class is strongly connected within itself: the block `M_{γ,γ}` is irreducible. -/
lemma isIrreducible_classBlock {R : Type*} [Zero R] (M : Matrix n n R) (i : n) :
    IsIrreducible (classBlock M i) := by
  have key : ∀ x y : n, Access M x y → ∀ (hx : x ∈ classSet M i) (hy : y ∈ classSet M i),
      Access (classBlock M i) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y h
    induction h with
    | refl => intro hx hy; exact Access.refl _ _
    | tail hxu huy ih =>
      rename_i u y
      intro hx hy
      have hu : u ∈ classSet M i :=
        ⟨(hx : Comm M i x).1.trans hxu, (Access.of_edge huy).trans (hy : Comm M i y).2⟩
      refine (ih hx hu).trans (Access.of_edge ⟨fun h => huy.1 (congrArg Subtype.val h), ?_⟩)
      exact huy.2
  intro x y
  exact key x y ((x.2 : Comm M i x).2.trans (y.2 : Comm M i y).1) x.2 y.2

/-- Being basic is a property of the class. -/
lemma classInv_isBasic (M : Matrix n n ℂ) : ClassInv M (IsBasic M) := by
  intro a b h
  unfold IsBasic classBlock
  rw [classSet_eq h]

lemma isMetzler_blockOf {M : Matrix n n ℂ} (h : IsMetzler M) (S : Set n) :
    IsMetzler (blockOf M S) :=
  ⟨fun x y => h.1 x y, fun x y hxy => h.2 x y fun h' => hxy (Subtype.ext h')⟩

lemma map_ofReal_inv {m : Type*} [Fintype m] [DecidableEq m] {B : Matrix m m ℝ}
    (h : IsUnit B.det) : (B.map Complex.ofReal)⁻¹ = B⁻¹.map Complex.ofReal := by
  apply inv_eq_right_inv
  show B.map Complex.ofRealHom * B⁻¹.map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, mul_nonsing_inv _ h]
  exact Matrix.map_one _ (by simp) (by simp)

/-- The hypotheses on the diagonal blocks. -/
theorem block_hyp {Ω : Set ℂ} (hΩ : IsOpen Ω) {A : ℂ → Matrix n n ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) Ω) {α : ℝ} (hα : (α : ℂ) ∈ Ω)
    (hMetz : ∀ s : ℝ, (s : ℂ) ∈ Ω → IsMetzler (A s)) (hzero : specAbs (A α) = 0)
    {η : ℝ} (hη : η = 1 ∨ η = -1)
    (hbasic : ∀ i, IsBasic (A α) i → ∃ c, 0 < η * c ∧
      (HasDerivWithinAt (fun s : ℝ => specAbs (blockOf (A s) (classSet (A α) i))) c (Ici α) α ∨
       HasDerivWithinAt (fun s : ℝ => specAbs (blockOf (A s) (classSet (A α) i))) c (Iic α) α))
    (i : n) :
    (∀ᶠ z in 𝓝[≠] (α : ℂ), IsUnit (blockOf (A z) (classSet (A α) i)).det) ∧
    ∃ G : Matrix (classSet (A α) i) (classSet (A α) i) ℝ,
      Tendsto (fun z : ℂ => (z - (α : ℂ)) ^ (if IsBasic (A α) i then 1 else 0) •
        (blockOf (A z) (classSet (A α) i))⁻¹) (𝓝[≠] (α : ℂ)) (𝓝 (G.map Complex.ofReal)) ∧
      ∀ x y, (-η) ^ (if IsBasic (A α) i then 1 else 0) * G x y < 0 := by
  set S := classSet (A α) i
  have hcont : ∀ x y : n, Tendsto (fun z => A z x y) (𝓝 (α : ℂ)) (𝓝 (A α x y)) := fun x y =>
    ((hA x y).continuousOn.continuousAt (hΩ.mem_nhds hα)).tendsto
  have hbcont : Tendsto (fun z => blockOf (A z) S) (𝓝 (α : ℂ)) (𝓝 (blockOf (A α) S)) :=
    tendsto_matrix_iff.2 fun x y => hcont x y
  by_cases hb : IsBasic (A α) i
  · simp only [hb, ite_true, pow_one]
    obtain ⟨c, hc, hc'⟩ := hbasic i hb
    have hc0 : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact lt_irrefl 0 hc
    obtain ⟨D, hD0, hD, hunit, R, hR, hRpos, hRneg⟩ :=
      proposition_2_1 (A := fun z => blockOf (A z) S) hΩ (fun x y => hA x y) hα
        (fun s hs => isMetzler_blockOf (hMetz s hs) S) (by rw [← hzero]; exact hb)
        (isIrreducible_classBlock (A α) i) ⟨c, hc0, hc'⟩
    have hDc : D = c := by
      rcases hc' with h | h
      · exact (uniqueDiffOn_Ici α α (Set.mem_Ici.2 le_rfl)).eq_deriv _ hD.hasDerivWithinAt h
      · exact (uniqueDiffOn_Iic α α (Set.mem_Iic.2 le_rfl)).eq_deriv _ hD.hasDerivWithinAt h
    refine ⟨hunit, R, hR, fun x y => ?_⟩
    rcases hη with rfl | rfl
    · have := hRpos (by rw [hDc]; linarith) x y; linarith
    · have := hRneg (by rw [hDc]; linarith) x y; linarith
  · simp only [hb, ite_false, pow_zero, one_smul, one_mul]
    have hneg : specAbs (blockOf (A α) S) < 0 := by
      have h1 := specAbs_classBlock_le (A α) i
      rw [hzero] at h1
      refine lt_of_le_of_ne h1 fun h => hb ?_
      unfold IsBasic; rw [hzero]; exact h
    set Bγ : Matrix S S ℝ := (blockOf (A α) S).map Complex.re
    have hmet := isMetzler_blockOf (hMetz α hα) S
    have hBγ : Bγ.map Complex.ofReal = blockOf (A α) S := map_re_map_ofReal hmet.1
    have hBM : IsMetzlerR Bγ := fun x y hxy => hmet.2 x y hxy
    have hpat : ∀ a b : S, a ≠ b → (classBlock (A α) i a b ≠ 0 ↔ Bγ a b ≠ 0) := by
      intro a b _
      have him : (A α a b).im = 0 := (hMetz α hα).1 a b
      show A α a b ≠ 0 ↔ (A α a b).re ≠ 0
      constructor
      · intro h h'; exact h (Complex.ext h' him)
      · intro h h'; exact h (by rw [h']; simp)
    have hBirr : IsIrreducible Bγ := fun x y =>
      (access_iff_of_pattern hpat).1 (isIrreducible_classBlock (A α) i x y)
    obtain ⟨hdet, hinv⟩ := inv_neg_of_specAbs_neg hBM hBirr (by rw [hBγ]; exact hneg)
    have hdetC : (blockOf (A α) S).det ≠ 0 := by
      have h1 : (Bγ.map Complex.ofReal).det = (Bγ.det : ℂ) :=
        (RingHom.map_det Complex.ofRealHom Bγ).symm
      rw [← hBγ, h1]
      exact_mod_cast hdet.ne_zero
    refine ⟨?_, Bγ⁻¹, ?_, fun x y => hinv x y⟩
    · have h1 : Tendsto (fun z => (blockOf (A z) S).det) (𝓝 (α : ℂ))
          (𝓝 (blockOf (A α) S).det) := (continuous_id.matrix_det.tendsto _).comp hbcont
      exact ((h1.eventually_ne hdetC).mono fun z hz => isUnit_iff_ne_zero.2 hz).filter_mono
        nhdsWithin_le_nhds
    · rw [← map_ofReal_inv hdet, hBγ]
      have hinvc : ContinuousAt Inv.inv (blockOf (A α) S) :=
        continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdetC)
      exact (hinvc.tendsto.comp hbcont).mono_left nhdsWithin_le_nhds

end Reducible

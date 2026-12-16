import Reducible.Classes

/-!
# Chains of classes

A chain of classes `(γ_{i₁}, …, γ_{i_ℓ})` is represented by the list of vertices
`[i₁, …, i_ℓ]` (`IsChain`). For a predicate `p` on vertices that is constant on classes (in the
paper, "the class is basic"), the length of a chain is the number of its entries satisfying `p`.

`chainMax M p m k` is the length of the longest chain from the class of `m` to the class of `k`.
The two key facts used in the proof of Theorem 3.1:

* `chainMax_cons_le`: if `γ_m ≺ γ_b ⪯ γ_k`, prepending `γ_m` to a chain from `γ_b` gives
  `[p m] + chainMax b k ≤ chainMax m k`;
* `exists_edge_chainMax`: if `γ_m ≺ γ_k`, the longest chain may be taken to be *direct* at its
  first step: there is an edge `a → b` with `a ∈ γ_m`, `b ∉ γ_m` and
  `chainMax m k = [p m] + chainMax b k` (every chain is nested in a direct chain).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Reducible

open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Zero R] {M : Matrix n n R}

/-- `l` is a chain from the class of `m` to the class of `k`. -/
def IsChainFrom (M : Matrix n n R) (m k : n) (l : List n) : Prop :=
  IsChain M l ∧ ∃ h : l ≠ [], Comm M m (l.head h) ∧ Comm M (l.getLast h) k

lemma isChain_cons_iff {a : n} {l : List n} :
    IsChain M (a :: l) ↔ (∀ y ∈ l.head?, StrictAccess M a y) ∧ IsChain M l :=
  List.isChain_cons

lemma isChain_cons_cons' {a b : n} {l : List n} :
    IsChain M (a :: b :: l) ↔ StrictAccess M a b ∧ IsChain M (b :: l) :=
  List.isChain_cons_cons

lemma IsChain.rel_of_mem {a : n} {l : List n} (h : IsChain M (a :: l)) :
    ∀ y ∈ l, StrictAccess M a y := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [isChain_cons_cons'] at h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact h.1.trans (ih h.2 y hy)

lemma IsChain.of_cons {a : n} {l : List n} (h : IsChain M (a :: l)) : IsChain M l :=
  (isChain_cons_iff.1 h).2

lemma IsChain.nodup {l : List n} (h : IsChain M l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    refine List.nodup_cons.2 ⟨fun ha => StrictAccess.irrefl a (h.rel_of_mem a ha), ih h.of_cons⟩

lemma IsChain.length_le {l : List n} (h : IsChain M l) : l.length ≤ Fintype.card n := by
  have := h.nodup.length_le_card
  simpa using this

lemma IsChain.access_of_mem {a : n} {l : List n} (h : IsChain M (a :: l)) {y : n}
    (hy : y ∈ a :: l) : Access M a y := by
  rcases List.mem_cons.1 hy with rfl | hy
  · exact Access.refl M _
  · exact (h.rel_of_mem y hy).1

lemma IsChainFrom.access {m k : n} {l : List n} (h : IsChainFrom M m k l) : Access M m k := by
  obtain ⟨hc, hne, h1, h2⟩ := h
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  exact h1.1.trans ((hc.access_of_mem (List.getLast_mem hne)).trans h2.1)

variable (M) (p : n → Prop)

/-- The length of the longest chain from the class of `m` to the class of `k`. -/
noncomputable def chainMax (m k : n) : ℕ :=
  sSup {c | ∃ l, IsChainFrom M m k l ∧ l.countP (p ·) = c}

variable {M p}

lemma bddAbove_counts (m k : n) :
    BddAbove {c | ∃ l, IsChainFrom M m k l ∧ l.countP (p ·) = c} :=
  ⟨Fintype.card n, by
    rintro _ ⟨l, hl, rfl⟩
    exact (List.countP_le_length).trans hl.1.length_le⟩

lemma le_chainMax {m k : n} {l : List n} (hl : IsChainFrom M m k l) :
    l.countP (p ·) ≤ chainMax M p m k :=
  le_csSup (bddAbove_counts m k) ⟨l, hl, rfl⟩

lemma exists_isChainFrom {m k : n} (h : Access M m k) : ∃ l, IsChainFrom M m k l := by
  by_cases hk : Access M k m
  · exact ⟨[m], List.isChain_singleton m, List.cons_ne_nil _ _, Comm.refl M m, ⟨h, hk⟩⟩
  · refine ⟨[m, k], List.isChain_pair.2 ⟨h, hk⟩, List.cons_ne_nil _ _, Comm.refl M m, ?_⟩
    exact Comm.refl M k

lemma exists_chainMax {m k : n} (h : Access M m k) :
    ∃ l, IsChainFrom M m k l ∧ l.countP (p ·) = chainMax M p m k := by
  obtain ⟨l, hl⟩ := exists_isChainFrom h
  exact Nat.sSup_mem (s := {c | ∃ l, IsChainFrom M m k l ∧ l.countP (p ·) = c})
    ⟨_, l, hl, rfl⟩ (bddAbove_counts m k)

/-- `p` is constant on classes. -/
def ClassInv (M : Matrix n n R) (p : n → Prop) : Prop := ∀ a b, Comm M a b → (p a ↔ p b)

/-- Within one class, the only chains have one element. -/
lemma chainMax_of_comm (hp : ClassInv M p) {m k : n} (h : Comm M m k) :
    chainMax M p m k = if p m then 1 else 0 := by
  have hchain : ∀ l, IsChainFrom M m k l → l.countP (p ·) = if p m then 1 else 0 := by
    rintro l ⟨hc, hne, h1, h2⟩
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    cases l' with
    | nil =>
      simp only [List.head_cons] at h1
      by_cases hpm : p m
      · simp [(hp m a h1).1 hpm, hpm]
      · have : ¬p a := fun h => hpm ((hp m a h1).2 h)
        simp [this, hpm]
    | cons b l'' =>
      exfalso
      have hlast := hc.rel_of_mem _ (List.getLast_mem (List.cons_ne_nil b l''))
      rw [List.getLast_cons (List.cons_ne_nil b l'')] at h2
      simp only [List.head_cons] at h1
      exact hlast.2 (h2.1.trans (h.2.trans h1.1))
  obtain ⟨l, hl, hl'⟩ := exists_chainMax (p := p) h.1
  rw [← hl', hchain l hl]

/-- Prepending: if `γ_m ≺ γ_b` and `b` has access to `k`, then
`[p m] + chainMax b k ≤ chainMax m k`. -/
lemma chainMax_cons_le {m b k : n} (hmb : StrictAccess M m b) (hbk : Access M b k) :
    (if p m then 1 else 0) + chainMax M p b k ≤ chainMax M p m k := by
  obtain ⟨l, ⟨hc, hne, h1, h2⟩, hl⟩ := exists_chainMax (p := p) hbk
  have hml : StrictAccess M m (l.head hne) :=
    ⟨hmb.1.trans h1.1, fun h => hmb.2 (h1.1.trans h)⟩
  have hc' : IsChainFrom M m k (m :: l) := by
    refine ⟨?_, List.cons_ne_nil _ _, Comm.refl M m, ?_⟩
    · obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact isChain_cons_cons'.2 ⟨hml, hc⟩
    · rwa [List.getLast_cons hne]
  have := le_chainMax (p := p) hc'
  rw [List.countP_cons, hl] at this
  by_cases hpm : p m <;> simp [hpm] at this ⊢ <;> omega

/-- The longest chain from `γ_m ≺ γ_k` is direct at its first step. -/
lemma exists_edge_chainMax (hp : ClassInv M p) {m k : n} (hmk : Access M m k)
    (hnc : ¬Comm M m k) :
    ∃ a b, Comm M m a ∧ Edge M a b ∧ ¬Comm M m b ∧ Access M b k ∧
      chainMax M p m k = (if p m then 1 else 0) + chainMax M p b k := by
  obtain ⟨l, ⟨hc, hne, h1, h2⟩, hl⟩ := exists_chainMax (p := p) hmk
  obtain ⟨i1, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head_cons] at h1
  have hrest : rest ≠ [] := by
    rintro rfl
    simp only [List.getLast_singleton] at h2
    exact hnc (h1.trans h2)
  obtain ⟨i2, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest
  have h12 : StrictAccess M i1 i2 := (isChain_cons_cons'.1 hc).1
  have hcrest : IsChain M (i2 :: rest') := hc.of_cons
  have hm2 : Access M m i2 := h1.1.trans h12.1
  have hnc2 : ¬Comm M m i2 := fun h => h12.2 (h.2.trans h1.1)
  obtain ⟨a, b, ha, hab, hb, hb2⟩ := exists_exit_edge hm2 hnc2
  have hlast : Comm M ((i2 :: rest').getLast (List.cons_ne_nil _ _)) k := by
    rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h2
  have hbk : Access M b k :=
    hb2.trans ((hcrest.access_of_mem (List.getLast_mem _)).trans hlast.1)
  -- a chain from `b` to `k` at least as long as `i2 :: rest'`
  have hge : (i2 :: rest').countP (p ·) ≤ chainMax M p b k := by
    by_cases hb2' : Access M i2 b
    · exact le_chainMax ⟨hcrest, List.cons_ne_nil _ _, ⟨hb2, hb2'⟩, hlast⟩
    · have hc' : IsChainFrom M b k (b :: i2 :: rest') :=
        ⟨isChain_cons_cons'.2 ⟨⟨hb2, hb2'⟩, hcrest⟩, List.cons_ne_nil _ _, Comm.refl M b,
          by rwa [List.getLast_cons (List.cons_ne_nil _ _)]⟩
      have := le_chainMax (p := p) hc'
      rw [List.countP_cons] at this
      omega
  have hmb : StrictAccess M m b :=
    ⟨ha.1.trans (Access.of_edge hab), fun h => hb ⟨ha.1.trans (Access.of_edge hab), h⟩⟩
  refine ⟨a, b, ha, hab, hb, hbk, le_antisymm ?_ (chainMax_cons_le hmb hbk)⟩
  rw [← hl, List.countP_cons]
  have hpi : p i1 ↔ p m := (hp m i1 h1).symm
  by_cases hpm : p m
  · have : p i1 := hpi.2 hpm
    simp only [hpm, this, decide_true, ite_true]; omega
  · have : ¬p i1 := fun h => hpm (hpi.1 h)
    simp only [hpm, this, decide_false, ite_false, Bool.false_eq_true]; omega

end Reducible

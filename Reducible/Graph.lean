import Reducible.Basic

/-!
# Elementary facts about the graph of a matrix

Access is reflexive and transitive, communication is an equivalence relation, and the graph
depends only on the zero pattern of the off-diagonal entries.
-/

open Matrix Finset

namespace Reducible

variable {n R : Type*} [Zero R]

section
variable (M : Matrix n n R)

lemma Access.refl (i : n) : Access M i i := Relation.ReflTransGen.refl

lemma Access.trans {M : Matrix n n R} {i j k : n} (h₁ : Access M i j) (h₂ : Access M j k) :
    Access M i k := Relation.ReflTransGen.trans h₁ h₂

lemma Access.of_edge {M : Matrix n n R} {i j : n} (h : Edge M i j) : Access M i j :=
  Relation.ReflTransGen.single h

lemma Access.of_ne {M : Matrix n n R} {i j : n} (hij : i ≠ j) (h : M i j ≠ 0) : Access M i j :=
  Access.of_edge ⟨hij, h⟩

lemma Comm.refl (i : n) : Comm M i i := ⟨Access.refl M i, Access.refl M i⟩

lemma Comm.symm {M : Matrix n n R} {i j : n} (h : Comm M i j) : Comm M j i := ⟨h.2, h.1⟩

lemma Comm.trans {M : Matrix n n R} {i j k : n} (h₁ : Comm M i j) (h₂ : Comm M j k) :
    Comm M i k := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

lemma mem_classSet_self (i : n) : i ∈ classSet M i := Comm.refl M i

lemma classSet_eq {M : Matrix n n R} {i j : n} (h : Comm M i j) : classSet M i = classSet M j := by
  ext k
  exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩

lemma StrictAccess.trans {M : Matrix n n R} {i j k : n} (h₁ : StrictAccess M i j)
    (h₂ : StrictAccess M j k) : StrictAccess M i k :=
  ⟨h₁.1.trans h₂.1, fun h => h₂.2 (h.trans h₁.1)⟩

lemma StrictAccess.irrefl {M : Matrix n n R} (i : n) : ¬StrictAccess M i i :=
  fun h => h.2 (Access.refl M i)

end

/-- A path that leaves the class of `i` leaves it along an edge: if `i` has access to `j` and
`j` is not in the class of `i`, there is an edge `a → b` with `a` in the class of `i`, `b` not in
it, and `b` has access to `j`. -/
lemma exists_exit_edge {M : Matrix n n R} {i j : n} (h : Access M i j) (hj : ¬Comm M i j) :
    ∃ a b, Comm M i a ∧ Edge M a b ∧ ¬Comm M i b ∧ Access M b j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd (Comm.refl M j) hj
  | head hab hbj ih =>
    rename_i a b
    by_cases hb : Comm M a b
    · obtain ⟨c, d, hc, hcd, hd, hdj⟩ := ih fun h => hj (hb.trans h)
      exact ⟨c, d, hb.trans hc, hcd, fun h => hd (hb.symm.trans h), hdj⟩
    · exact ⟨a, b, Comm.refl M a, hab, hb, hbj⟩

/-- The graph depends only on which off-diagonal entries are nonzero. -/
lemma access_mono {S : Type*} [Zero S] {M : Matrix n n R} {N : Matrix n n S}
    (h : ∀ i j, i ≠ j → M i j ≠ 0 → N i j ≠ 0) {i j : n} (hij : Access M i j) :
    Access N i j :=
  Relation.ReflTransGen.mono (fun a b (hab : Edge M a b) => (⟨hab.1, h a b hab.1 hab.2⟩ : Edge N a b))
    i j hij

lemma access_iff_of_pattern {S : Type*} [Zero S] {M : Matrix n n R} {N : Matrix n n S}
    (h : ∀ i j, i ≠ j → (M i j ≠ 0 ↔ N i j ≠ 0)) {i j : n} : Access M i j ↔ Access N i j :=
  ⟨access_mono fun a b hab => (h a b hab).1, access_mono fun a b hab => (h a b hab).2⟩

lemma access_transpose {M : Matrix n n R} {i j : n} : Access Mᵀ i j ↔ Access M j i := by
  constructor
  · intro h
    induction h with
    | refl => exact Access.refl M i
    | tail _ hbc ih => exact (Access.of_edge ⟨hbc.1.symm, hbc.2⟩).trans ih
  · intro h
    induction h with
    | refl => exact Access.refl _ _
    | tail _ hbc ih => exact (Access.of_edge (M := Mᵀ) ⟨hbc.1.symm, hbc.2⟩).trans ih

lemma IsIrreducible.transpose {M : Matrix n n R} (h : IsIrreducible M) : IsIrreducible Mᵀ :=
  fun i j => access_transpose.2 (h j i)

end Reducible

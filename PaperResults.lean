/-
# Check of all formalized results, in the order of the paper

Run from this folder (after `lake build`):

    lake env lean PaperResults.lean

Each line `#paper "label" name₁ name₂ …` names a result (by its LaTeX label in
MMreducible_JAP.tex) and the Lean theorems that prove it. For each line, Lean checks that every
theorem is fully proved and uses only the three standard axioms of Mathlib (`propext`,
`Classical.choice`, `Quot.sound`). A `sorry` or any other axiom gives an error.
-/
import Reducible

open Lean Elab Command Reducible

/-- Standard axioms used by Mathlib. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#paper "label" n₁ n₂ …`: check that the theorems `nᵢ` use only standard axioms. -/
elab "#paper " label:str names:ident* : command => do
  let mut shown : Array String := #[]
  for n in names do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
    let axs ← liftCoreM <| collectAxioms name
    let bad := axs.filter (fun a => a ∉ standardAxioms)
    unless bad.isEmpty do
      throwErrorAt n m!"{label.getString}: {name} depends on {bad.toList}"
    shown := shown.push (toString n.getId)
  logInfo m!"OK  {label.getString}: {", ".intercalate shown.toList}"

/-! Section 2: the irreducible case -/
#paper "lem:PF (Lemma 2.2, Perron–Frobenius for Metzler matrices)" perron_frobenius
#paper "lem:Ortega (Lemma 2.3, replaced by: derivative of the Perron root)" hasDerivAt_specAbs
#paper "lem:Keldysh (Lemma 2.4, simple-eigenvalue case)" tendsto_smul_inv_of_simple
#paper "thm:irreducible (Proposition 2.1)" proposition_2_1

/-! Section 3: the general case -/
#paper "basic classes exist" exists_isBasic
#paper "lem:Metzlerinverse (Lemma 3.2, irreducible case)" inv_neg_of_specAbs_neg
#paper "lem:triangularinverse (Lemma 3.3, as a row-block recursion)" inv_apply_eq_sum
#paper "thm:main (Theorem 3.1)" theorem_3_1
#paper "thm:Rothblum (Theorem 3.4)" rothblum

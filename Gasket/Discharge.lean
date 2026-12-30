import Gasket.BoettcherProof
import Gasket.SchoenfliesProof
import Gasket.CaratheodoryProof
import Gasket.NoIndifferentProof
import Gasket.ManeProof
import Gasket.RigidityProof
import Gasket.QuasiSymProof
import Gasket.Wandering

/-!
# The command `discharge`

The theorems of the project have the theorems of the literature which they use as explicit hypotheses, so that one can read off what each of them needs.
All these hypotheses are proved. `discharge foo` puts the proofs in: it adds the theorem `Gasket.Full.foo`, which is `Gasket.foo` without these hypotheses.
The new theorem is checked by the kernel like any other.
-/

namespace Gasket

open Lean Elab Command Meta

/-- the hypotheses which `discharge` removes, with their proofs -/
def dischargeTable : List (Name × Name) :=
  [(``Boettcher, ``boettcher), (``Schoenflies, ``schoenflies), (``Caratheodory, ``caratheodory), (``Mane, ``mane), (``NoIndifferent, ``noIndifferent),
    (``ThurstonMS, ``thurstonMS), (``ERSMS, ``ersMS), (``SullivanG, ``sullivanG)]

/-- `discharge foo` adds the theorem `Gasket.Full.foo`: the theorem `Gasket.foo` without the hypotheses from the literature -/
elab "discharge " ids:ident+ : command => do
  for id in ids do
    let c ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let newName := `Gasket.Full ++ c.replacePrefix `Gasket .anonymous
    liftTermElabM do
      let info ← getConstInfo c
      let us := info.levelParams.map mkLevelParam
      let (type, value, k) ← forallTelescope (info.instantiateTypeLevelParams us) fun xs body => do
        let mut keep : Array Expr := #[]
        let mut hyps : Array Expr := #[]
        let mut proofs : Array Expr := #[]
        for x in xs do
          match (← inferType x) with
          | .const h _ =>
            match dischargeTable.lookup h with
            | some p => hyps := hyps.push x; proofs := proofs.push (mkConst p)
            | none => keep := keep.push x
          | _ => keep := keep.push x
        let e := (mkAppN (mkConst c us) xs).replaceFVars hyps proofs
        return (← mkForallFVars keep (body.replaceFVars hyps proofs), ← mkLambdaFVars keep e, hyps.size)
      if k = 0 then throwErrorAt id "`{c}` has none of the hypotheses"
      addDecl (.thmDecl { name := newName, levelParams := info.levelParams, type, value })
      if let some doc ← findDocString? (← getEnv) c then
        addDocStringCore newName doc
      addDeclarationRangesFromSyntax newName id

end Gasket

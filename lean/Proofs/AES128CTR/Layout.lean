import Proofs.Keccak256.InstructionBytes

namespace Crypto.AES128CTR

open Crypto.HMACSHA256 (Flow)
open Crypto.Keccak256 (byteLength decodeSequence)

/-- Validate instruction boundaries, the complete call list, and local
control targets in one pass over the decoded program. -/
def checkedRoutine {Instruction : Type}
    (decode : Array UInt8 → Option Instruction) (width : Instruction → Nat)
    (flow : Nat → Instruction → Option Flow) (entry : Nat) (image : List (Array UInt8))
    (calls : List (Nat × Int)) (returnOffset : Nat) : Bool :=
  ((do
    let sites ← decodeSequence decode width (byteLength image) 0 image
    let targets := sites.map (fun (site : Nat × Instruction) => ((entry + site.1 : Nat) : Int))
    let ends ← sites.mapM fun (off, instruction) => do
      let control ← flow (entry + off) instruction
      return (off, control)
    let actualCalls := ends.filterMap fun (off, control) =>
      match control with
      | Flow.call target => some (off, target)
      | _ => none
    let returns := ends.filterMap fun (off, control) =>
      match control with
      | Flow.ret => some off
      | _ => none
    return actualCalls == calls && returns == [returnOffset] && ends.getLast?.map Prod.fst == some returnOffset &&
      ends.all (fun (_, control) =>
        match control with
        | Flow.jump dst | Flow.branch dst => targets.contains dst
        | _ => true)) : Option Bool).getD false

end Crypto.AES128CTR

import Proofs.AES128CTR.Layout

set_option autoImplicit false
namespace Crypto.Kzg.BatchImages
open Crypto.HMACSHA256 (Flow)
open Crypto.Keccak256 (decodeSequence byteLength)

/-- The batch wrappers have several return instructions. Check all call
destinations, all local branches and the existence of a returning path's
terminal instruction without assuming a single shared epilogue. -/
def layout {α : Type} (decode : Array UInt8 → Option α) (width : α → Nat)
    (flow : Nat → α → Option Flow) (bytes : List (Array UInt8))
    (expected : List (Nat × String × Int)) : Bool :=
  ((do
    let sites ← decodeSequence decode width (byteLength bytes) 0 bytes
    let starts := sites.map (fun s => Int.ofNat s.1)
    let edges ← sites.mapM fun (off, op) => do
      return (off, ← flow off op)
    let calls := edges.filterMap fun (off, edge) =>
      match edge with
      | .call target => some (off, target)
      | _ => none
    return calls == expected.map (fun e => (e.1, e.2.2)) &&
      edges.any (fun e => match e.2 with | .ret => true | _ => false) &&
      edges.all (fun e => match e.2 with
        | .jump dest | .branch dest => starts.contains dest
        | _ => true)) : Option Bool).getD false

/-- The linked SHA routine is outside the BLS object. Its displacement is
specific to the load profile, while the other instruction bytes are fixed. -/
def shaCalls {α : Type} (decode : Array UInt8 → Option α) (width : α → Nat)
    (flow : Nat → α → Option Flow) (bytes : List (Array UInt8)) (idx : Nat)
    (profiles : List (String × Int × Array UInt8)) : Bool :=
  let off := byteLength (bytes.take idx)
  !profiles.isEmpty && profiles.all fun (_, dest, raw) =>
    match decode raw, bytes[idx]? with
    | some instr, some orig =>
      width instr == raw.size && raw.size == orig.size &&
      match flow off instr with
      | some (.call address) => address == dest
      | _ => false
    | _, _ => false

end Crypto.Kzg.BatchImages

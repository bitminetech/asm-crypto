import Models.BlsXmdProfiles
import Proofs.HMACSHA256.CodeLayout

set_option autoImplicit false
namespace Crypto.BlsXmd

open Crypto.HMACSHA256

/-- The checked entry has distinct returns for expansion, length and space. -/
def checkedEntry (routine : Routine) (decode : Nat → Option (Nat × Flow))
    (calls : List (Nat × Int)) (returns : List Nat) : Bool :=
  match scan decode routine.image.size 0 routine.image.size with
  | none => false
  | some sites =>
    let hasLocalTarget (target : Int) : Bool :=
      sites.any fun i => routine.offset + i.offset == target
    let seenCalls := sites.filterMap fun i =>
      match i.flow with
      | .call t => some (i.offset, t)
      | _ => none
    let seenReturns := sites.filterMap fun i =>
      if i.flow = .ret then some i.offset else none
    seenCalls == calls && seenReturns == returns &&
      sites.all fun i =>
        let hasNext := hasLocalTarget (routine.offset + i.offset + i.width)
        match i.flow with
        | .next | .repeat | .call _ => hasNext
        | .branch t => hasNext && hasLocalTarget t
        | .jump t => hasLocalTarget t
        | .ret => true

end Crypto.BlsXmd

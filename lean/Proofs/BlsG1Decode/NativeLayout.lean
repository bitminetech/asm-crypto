import Proofs.HMACSHA256.CodeLayout

namespace Crypto.BlsG1Decode

open Crypto.HMACSHA256 (Flow scan)

/-- The decoder has two return instructions and two calls to distinct checked callees. -/
def checkedLayout (decode : Nat → Option (Nat × Flow)) (size : Nat)
    (calls : List (Nat × Int)) (returns : List Nat) : Bool :=
  match scan decode size 0 size with
  | none => false
  | some sites =>
    let hasTarget (target : Int) := sites.any (fun site => (site.offset : Int) == target)
    let callSites := sites.filterMap fun site =>
      match site.flow with
      | .call target => some (site.offset, target)
      | _ => none
    let returnSites := (sites.filter (fun site => site.flow == .ret)).map (·.offset)
    callSites == calls && returnSites == returns &&
      sites.all fun site =>
        let next := hasTarget (site.offset + site.width)
        match site.flow with
        | .next | .repeat | .call _ => next
        | .branch target => next && hasTarget target
        | .jump target => hasTarget target
        | .ret => true

end Crypto.BlsG1Decode

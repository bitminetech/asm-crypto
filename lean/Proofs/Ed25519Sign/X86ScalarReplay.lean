import Proofs.Ed25519Sign.X86Schedule
import Proofs.X86_64.LinkedExecution
import Proofs.X86_64.LocalReplay

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)

theorem Replay.ofLinked {Image : Type} {family : Family Image} {scope auth before events after}
    (path : LinkedReplay family auth before events after)
    (rights : ScopedAuthority scope auth)
    (owned : ∀ r j, j < byteLength (family.bytes r) →
      scope.protected (family.address r + BitVec.ofNat 64 j)) :
    Replay scope before events after := by
  induction path with
  | nil => exact .nil _
  | @step s out r i events data live fetched form observed grants tail ih =>
    have access : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a seen p h => (grants.2 a seen p h).2)
    have effects : SafeEffect s i data :=
      ⟨family.platform form s live, fun m => family.memory_effect form s m data live observed⟩
    exact .step ⟨family.decoder r, family.bytes r, family.address r, owned r, fetched⟩ live effects access ih

theorem Replay.ofScalar {bytes : List (Array UInt8)} {base : Val} {scope auth before after ops events}
    (path : Crypto.X86_64.LocalReplay.Replay bytes base auth before ops events after)
    (rights : ScopedAuthority scope auth)
    (owned : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j)) :
    Replay scope before events after := by
  induction path with
  | nil => exact .nil _
  | @step s out i code events data live fetched form observed grants later ih =>
    have access : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a seen p h => (grants.2 a seen p h).2)
    have effects : SafeEffect s i data :=
      ⟨form.platform live, fun m => Crypto.Kzg.FrMul.X86_64.memory_effect i s m data form live observed⟩
    exact .step ⟨Crypto.Kzg.FrMul.X86_64.decodeChunk, bytes, base, owned, fetched⟩ live effects access ih

#print axioms Replay.ofLinked
#print axioms Replay.ofScalar

end Crypto.Ed25519.Sign.X86_64

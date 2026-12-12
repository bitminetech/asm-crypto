import Proofs.Ed25519Sign.X86Geometry
import Proofs.Ed25519Expand.X86Trace

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)
open Crypto.SHA512Blocks.X86_64.Caller (Routine routineFetch)
open Crypto.SHA512Block.X86_64 (LinkedForm seedDecode decodeChunk)
open Crypto.Poly1305.X86_64 (decodeChunk)
open Crypto.Ed25519.Expand.X86_64 (ownedCode expandImage expandDecode hashOffset)
open private call_ready from Proofs.SHA512Block.X86LinkedEffects

private theorem shaForm_running {s : Cpu} {i : Instr} {data} (f : LinkedForm s i data) :
    s.ms = none := by
  cases f with
  | scalar live | multiply live | selectBelow _ _ _ live => exact live
  | direct d done => exact (call_ready s d done).1

private def expandFetch {scope windows base r state i}
    (owned : ownedCode windows base scope r)
    (decoded : Crypto.Ed25519.Expand.X86_64.fetch windows base r state = some i) :
    FetchSite scope state i := by
  cases r with
  | none => exact ⟨expandDecode, expandImage windows, base, owned, decoded⟩
  | some r =>
    let address := r.address (base + hashOffset windows)
    cases r with
    | wrapper => exact ⟨seedDecode, Routine.wrapper.image, address, owned, decoded⟩
    | init => exact ⟨Crypto.Poly1305.X86_64.decodeChunk, Routine.init.image, address, owned, decoded⟩
    | update => exact ⟨seedDecode, Routine.update.image, address, owned, decoded⟩
    | final => exact ⟨seedDecode, Routine.final.image, address, owned, decoded⟩
    | blocks => exact ⟨Crypto.SHA512Block.X86_64.decodeChunk, Routine.blocks.image, address, owned, decoded⟩

theorem Replay.ofExpand {scope windows base auth before events after}
    (path : Crypto.Ed25519.Expand.X86_64.Replay windows base auth before events after)
    (rights : ScopedAuthority scope auth)
    (owned : ∀ r, ownedCode windows base scope r) :
    Replay scope before events after := by
  induction path with
  | nil => exact .nil _
  | @step s out i data events r fetched form granted tail ih =>
    have access : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (granted.1 p h).2)
        (fun a seen p h => (granted.2 a seen p h).2)
    exact .step (expandFetch (owned r) fetched) (shaForm_running form) form.effects access ih

#print axioms Replay.ofExpand

end Crypto.Ed25519.Sign.X86_64

import Proofs.Ed25519Sign.X86Schedule
import Proofs.Ed25519PointEncode.X86NativePath

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)
open Crypto.SHA512Block.X86_64 (seedDecode)
open Crypto.Ed25519.PointEncode.X86_64 (NativeFetch NativePath encodeImage powerBase multiplyBase freezeBase)

structure EncodeFetchOwned (base : Val) (scope : BorrowScope) : Prop where
  encoder : ∀ j < byteLength encodeImage, scope.protected (base + BitVec.ofNat 64 j)
  power : ∀ j < byteLength Crypto.Ed25519.FePow.X86_64.instructions,
    scope.protected (powerBase base + BitVec.ofNat 64 j)
  multiply : ∀ j < byteLength Crypto.Ed25519.FeMul.X86_64.instructions,
    scope.protected (multiplyBase base + BitVec.ofNat 64 j)
  freeze : ∀ j < byteLength Crypto.Ed25519.Freeze.x86Instructions,
    scope.protected (freezeBase base + BitVec.ofNat 64 j)

private theorem encodeFetch {scope : BorrowScope} {base : Val} {s : Cpu} {i : Instr}
    (held : EncodeFetchOwned base scope) (decoded : NativeFetch base s i) :
    Nonempty (FetchSite scope s i) := by
  cases decoded with
  | encoder h => exact ⟨⟨Crypto.Poly1305.X86_64.decodeChunk, encodeImage, base, held.encoder, h⟩⟩
  | dispatch h => exact ⟨⟨seedDecode, encodeImage, base, held.encoder, h⟩⟩
  | power h => exact ⟨⟨Crypto.Ed25519.FePow.X86_64.powerDecode, _, powerBase base, held.power, h⟩⟩
  | multiply h => exact ⟨⟨Crypto.Poly1305.X86_64.decodeChunk, _, multiplyBase base, held.multiply, h⟩⟩
  | freeze h => exact ⟨⟨Crypto.Ed25519.Freeze.X86_64.decodeChunk, _, freezeBase base, held.freeze, h⟩⟩

theorem Replay.ofEncode {scope base auth before after events}
    (path : NativePath base auth before events after)
    (rights : ScopedAuthority scope auth)
    (held : EncodeFetchOwned base scope) :
    Replay scope before events after := by
  induction path with
  | nil => exact .nil _
  | @step s out i data rest live fetched form grants _ ih =>
    have safe : SafeEffect s i data := by
      refine ⟨?_, fun m => form.memory m live⟩
      cases form with
      | standard f _ => exact f.platform _ live
      | seed f _ => exact f.platform _ live
      | freeze f _ => exact f.platform _ live
    have access : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a seen p h => (grants.2 a seen p h).2)
    obtain ⟨site⟩ := encodeFetch held fetched
    exact .step site live safe access ih

#print axioms Replay.ofEncode

end Crypto.Ed25519.Sign.X86_64

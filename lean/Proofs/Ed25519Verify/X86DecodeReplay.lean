import Proofs.Ed25519Verify.X86DecodeCall
import Proofs.Ed25519PointDecode.X86Scheduled

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.Sign.X86_64 (Replay FetchSite SafeEffect)
open Crypto.Ed25519.PointDecode.X86_64
  (Caller Routine NativeFetch NativePath NativeForm textFootprint linkedArea powBase mulBase addBase subBase freezeBase resetTop)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem decoder_fetch {base : Val} {scope : BorrowScope} {s : Cpu} {i : Instr}
    (valid : (linkedArea base).Valid)
    (held : ∀ p, textFootprint base p → scope.protected p)
    (fetched : NativeFetch base s i) : Nonempty (FetchSite scope s i) := by
  have owns (r : Routine) (j : Nat) (bound : j < byteLength r.image) :
      scope.protected (r.address base + BitVec.ofNat 64 j) :=
    held _ ⟨r, caller_region_contains_offset _ (r.valid valid) _ bound⟩
  cases fetched with
  | dispatch h =>
    refine ⟨⟨_, _, _, ?_, h⟩⟩
    simpa [Routine.address, Routine.offset, Routine.image] using owns .decode
  | power h => exact ⟨⟨_, _, _, owns .pow, h⟩⟩
  | multiply h => exact ⟨⟨Crypto.Poly1305.X86_64.decodeChunk, _, _, owns .mul, h⟩⟩
  | add h => exact ⟨⟨Crypto.Ed25519.Add.X86_64.decodeChunk, _, _, owns .add, h⟩⟩
  | sub h => exact ⟨⟨Crypto.X25519.Add.X86_64.decodeChunk, _, _, owns .sub, h⟩⟩
  | freeze h => exact ⟨⟨Crypto.Ed25519.Freeze.X86_64.decodeChunk, _, _, owns .freeze, h⟩⟩

theorem decoder_replay {base : Val} {scope : BorrowScope} {auth : Authority}
    {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) (rights : ScopedAuthority scope auth)
    (valid : (linkedArea base).Valid) (held : ∀ p, textFootprint base p → scope.protected p) :
    Replay scope s events out := by
  induction path with
  | nil => exact .nil _
  | @step s out i data rest live fetched form grants _ ih =>
    have effects : SafeEffect s i data := by
      refine ⟨?_, fun m => form.memory m live⟩
      cases form with
      | clearTop eq _ =>
        subst i
        rw [resetTop _ live]
        rfl
      | standard f _ => exact f.platform _ live
      | seed f _ => exact f.platform _ live
      | freeze f _ => exact f.platform _ live
    have access : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a seen p h => (grants.2 a seen p h).2)
    obtain ⟨site⟩ := decoder_fetch valid held fetched
    exact .step site live effects access ih

end Crypto.Ed25519.Verify.X86_64

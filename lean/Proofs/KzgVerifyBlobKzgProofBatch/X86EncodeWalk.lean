import Proofs.KzgVerifyImpl.X86Schedule
import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeSerial

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.X86_64

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Transcript (Converted)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)
open Crypto.X86_64.Linked (LinkedReplay)

variable {parent : BorrowScope} {base : Address} {l : BlobRow} {p : Placement} {y : Bool}
    {adx : Bool} {rights other : Authority} {s t : Cpu}

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)

theorem permissions {c : Invocation base} (protect : Nested.CanRead c parent)
    (use : Nested.CanUse c parent) :
    ScopedAuthority parent c.serialAuthority ∧ Held (family base) parent := by
  refine ⟨⟨fun p h => protect p (c.serialScope.read p h),
    fun p h => use p (c.serialScope.write p h),
    fun p h => protect p (c.serialScope.exec p h)⟩,?_⟩
  intro r j h
  exact protect _ (.inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) j h⟩))

#print axioms permissions
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs

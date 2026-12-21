import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomStage
import Proofs.KzgVerifyBlobKzgProof.X86Schedule
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.NativeHash
open Crypto.Baseline (BorrowScope Authority Address)
open X86
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.FrFromDigest.X86_64 (Image Invocation)
open Crypto.Keccak256 (byteLength)

theorem scalarAccess {base : Val} {a b : Cpu} {trace : List Event} {auth : Authority}
    {sc : BorrowScope} {msg : Crypto.Reference.ByteList}
    (rights : ScopedAuthority sc auth)
    (sha : Crypto.X86_64.NativeSerial base a b msg msg.size auth trace) :
    Permits sc trace := by
  intro e i
  exact authorized_event rights (fun p located => (sha.fetch _ ⟨e,i,located⟩).1)
    (fun a used p located => (sha.data _ i a used p located).2)

theorem reductionRights {base : Val} (c : Invocation base) {sc : BorrowScope}
    (rights : ScopedAuthority sc c.authority) :
    ScopedAuthority sc c.serialAuthority ∧
    ∀ r : Crypto.Kzg.FrFromDigest.X86_64.Image, ∀ j < byteLength r.bytes, sc.protected (r.address base + BitVec.ofNat 64 j) := by
  refine ⟨⟨fun p h => rights.read p h.1,fun p h => rights.write p h.1,
    fun p h => rights.exec p h.1⟩,?_⟩
  intro r j hj
  apply rights.exec
  cases r
  · exact (c.codeRights _ (caller_region_contains_offset _ c.codeValid j hj)).2
  · exact (c.calleeRights _ (caller_region_contains_offset _ c.calleeValid j hj)).2

#print axioms scalarAccess
#print axioms reductionRights
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.NativeHash

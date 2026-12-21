import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReturnPair
import Proofs.KzgVerifyImpl.RISCVAmbient

set_option autoImplicit false
set_option maxRecDepth 96000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

theorem callDecode (p : Placement) (placed : p ∈ riscvShaCalls)
    (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt aesInstruction decodeChunk (Calls.bytes p) s riscvShaIndex := by
  simp only [riscvShaCalls,List.mem_cons,List.not_mem_nil,or_false] at placed
  rcases placed with rfl | rfl
  · exact wrapper_sail s profile riscvShaIndex (by decide +kernel)
  · sail_decode32 (0x86aea0ef#32) in s under profile as aesInstruction
      agrees ((fun idx => decodeChunk (Calls.bytes ("linux-riscv64-runner", -89424, #[239, 160, 174, 134]))[idx]!) riscvShaIndex)

theorem installedDecode (p : Placement) (placed : p ∈ riscvShaCalls)
    (s : RegisterMachine) (profile : DecodeProfile s)
    (idx : Nat) (inside : idx < (Calls.bytes p).length) :
    ChunkImageDecodeAt aesInstruction decodeChunk (Calls.bytes p) s idx := by
  by_cases h : idx = riscvShaIndex
  · subst idx
    exact callDecode p placed s profile
  have lt : idx < riscvInstructions.length := by simpa [Calls.bytes] using inside
  have eq : (Calls.bytes p)[idx]! = riscvInstructions[idx]! := by
    rw [getElem!_pos (Calls.bytes p) idx inside,getElem!_pos riscvInstructions idx lt]
    exact List.getElem_set_ne (Ne.symm h) inside
  unfold ChunkImageDecodeAt
  rw [eq]
  exact wrapper_sail s profile idx lt

theorem wrapper {p : Placement} {base : Addr} {s t : CPU} {e : Events}
    (run : PointArgs.Path p base s e t) (placed : p ∈ riscvShaCalls)
    (image : TextImage (Calls.bytes p) base s) : Walk s e t := by
  refine .scalar (base := base) image ⟨?_,installedDecode p placed⟩ ?_
  · simp only [riscvShaCalls,List.mem_cons,List.not_mem_nil,or_false] at placed
    rcases placed with rfl | rfl <;> decide +kernel
  · clear image
    induction run with
    | nil => exact .nil _
    | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih

#print axioms callDecode
#print axioms installedDecode
#print axioms wrapper
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native

import Proofs.BlsG2MulNegX.RISCVSailImages
import Proofs.RISCV64.Generated.SailBlsClearCofactorDecode
import Proofs.BlsClearCofactor.RISCVFamily
namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction valid)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

open Crypto.BlsG2Mul.Standard.RISCV64 (caller_of_aes combinedValid)

theorem wrapper_combined : (Crypto.BlsClearCofactorImage.riscvInstructions.all
      fun c => (Crypto.P256.PointMul.RISCV64.decodeChunk c).any combinedValid) = true := by decide +kernel

theorem child_valid (s : Crypto.RISCV64.CPU) (r : FullImage) :
    ((linkedAt s).bytes r).all
      (fun chunk => ((linkedAt s).decoder r chunk).any combinedValid) = true := by
  cases r with
  | main => exact wrapper_combined
  | child i => exact BlsG2MulNegX.RISCV64.child_valid (anchor s) i

theorem wrapper_packed : (Crypto.BlsClearCofactorImage.riscvInstructions.all
    (fun c => c.size == (if ((c[1]!.toBitVec).append c[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2))) = true := by decide +kernel

theorem image_packed (entry : Crypto.RISCV64.CPU) (r : FullImage) (chunk : Array UInt8)
    (member : chunk ∈ (linkedAt entry).bytes r) : ChunkPacked chunk := by
  cases r with
  | main => exact beq_iff_eq.mp (List.all_eq_true.mp wrapper_packed chunk member)
  | child i => exact BlsG2MulNegX.RISCV64.image_packed (anchor entry) i chunk member

theorem image_decode (entry : Crypto.RISCV64.CPU) (m : Machine) (r : FullImage)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((linkedAt entry).bytes r).length) :
    ChunkImageDecodeAt callerInstruction ((linkedAt entry).decoder r) ((linkedAt entry).bytes r) m i := by
  cases r with
  | main =>
    apply blsclearcofactorDecodeAtStarts m profile
    have eq := Option.some.inj blsclearcofactorDecodeStartsComplete
    rw [← eq]
    exact List.mem_range.mpr inside
  | child j => exact BlsG2MulNegX.RISCV64.image_decode (anchor entry) m j profile i inside

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : FullImage) {chunk : Array UInt8} {op : Crypto.X25519.Invert.RISCV64.Op}
    (member : chunk ∈ (linkedAt entry).bytes r) (parsed : (linkedAt entry).decoder r chunk = some op) :
    combinedValid op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member

#print axioms child_valid
#print axioms image_packed
#print axioms image_decode
#print axioms image_admissible
end Crypto.BlsClearCofactor.RISCV64

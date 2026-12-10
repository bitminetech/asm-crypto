import Proofs.BlsG1Mul.RISCVStandardSail
import Proofs.BlsG1Mul.RISCVStandardLinked

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction valid)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem caller_of_aes (width : Nat) (ast : instruction) (op : Crypto.AES128CTR.RISCV64.Op)
    (h : aesInstruction (width,ast) = some op) :
    callerInstruction (width,ast) = some (.core op) := by
  cases ast <;> simp only [callerInstruction] <;> try { rw [h]; rfl }
  case RTYPE arg =>
    rcases arg with ⟨r, l, d, operation⟩
    cases operation <;> simp_all [callerInstruction, aesInstruction, polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, scalarOp, Crypto.RISCV64.SailPort.scalar, expanded]

def combinedValid : Op → Bool
  | .core op => Crypto.AES128CTR.RISCV64.validAES op
  | .shiftRight .. => true

theorem wrapper_combined : (Crypto.BlsG1MulProfileImage.riscvInstructions.all
      fun c => (Crypto.P256.PointMul.RISCV64.decodeChunk c).any combinedValid) = true := by decide +kernel

theorem child_valid (s : Crypto.RISCV64.CPU) (r : Image) :
    ((imagesAt s).bytes r).all
      (fun chunk => ((imagesAt s).decoder r chunk).any combinedValid) = true := by
  cases r with
  | main => exact wrapper_combined
  | add r => cases r <;> dsimp only [imagesAt, decodeChild] <;> decide +kernel
  | double r => cases r <;> dsimp only [imagesAt, decodeChild] <;> decide +kernel

theorem wrapper_packed : (Crypto.BlsG1MulProfileImage.riscvInstructions.all
    (fun c => c.size == (if ((c[1]!.toBitVec).append c[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2))) = true := by decide +kernel

theorem image_packed (entry : Crypto.RISCV64.CPU) (r : Image) (chunk : Array UInt8)
    (member : chunk ∈ (imagesAt entry).bytes r) : ChunkPacked chunk := by
  cases r with
  | main => exact beq_iff_eq.mp (List.all_eq_true.mp wrapper_packed chunk member)
  | add r => exact r.verified.packed chunk member
  | double r => exact r.verified.packed chunk member

theorem image_decode (entry : Crypto.RISCV64.CPU) (m : Machine) (r : Image)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((imagesAt entry).bytes r).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt entry).decoder r) ((imagesAt entry).bytes r) m i := by
  cases r with
  | main =>
    apply blsg1mulprofileDecodeAtStarts m profile
    have eq := Option.some.inj blsg1mulprofileDecodeStartsComplete
    rw [← eq]
    exact List.mem_range.mpr inside
  | add r =>
    have cert := r.verified.decode m profile i inside
    obtain ⟨width,ast,op,decoded,projected,parsed⟩ := cert
    refine ⟨width,ast,.core op,decoded,caller_of_aes width ast op projected,?_⟩
    change Option.map Op.core (Crypto.AES128CTR.RISCV64.decodeChunk (r.bytes[i]!)) = some (.core op)
    rw [parsed]
    rfl
  | double r =>
    have cert := r.verified.decode m profile i inside
    obtain ⟨width,ast,op,decoded,projected,parsed⟩ := cert
    refine ⟨width,ast,.core op,decoded,caller_of_aes width ast op projected,?_⟩
    change Option.map Op.core (Crypto.AES128CTR.RISCV64.decodeChunk (r.bytes[i]!)) = some (.core op)
    rw [parsed]
    rfl

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : Image) {chunk : Array UInt8} {op : Op}
    (member : chunk ∈ (imagesAt entry).bytes r) (parsed : (imagesAt entry).decoder r chunk = some op) :
    combinedValid op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member

#print axioms caller_of_aes
#print axioms child_valid
#print axioms image_packed
#print axioms image_decode
#print axioms image_admissible
end Crypto.BlsG1Mul.Standard.RISCV64

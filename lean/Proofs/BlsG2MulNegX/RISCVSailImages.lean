import Proofs.BlsG2MulNegX.RISCVFamily
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction valid)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

open Crypto.BlsG2Mul.Standard.RISCV64 (caller_of_aes combinedValid)

private theorem aes_of_poly {width : Nat} {ast : instruction} {op : Crypto.Poly1305.RISCV64.Op}
    (project : polyInstruction (width, ast) = some op) :
    aesInstruction (width, ast) = some (.core op) := by
  unfold aesInstruction
  split
  next off r d eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, Crypto.RISCV64.SailPort.scalar, scalarOp] at project
  next r d eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, Crypto.RISCV64.SailPort.scalar, scalarOp] at project
  next imm r d eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, Crypto.RISCV64.SailPort.scalar, scalarOp] at project
  next off r eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, Crypto.RISCV64.SailPort.scalar, scalarOp] at project
  next =>
    rw [project]
    rfl

theorem wrapper_combined : (Crypto.BlsG2MulNegXImage.riscvInstructions.all
      fun c => (Crypto.P256.PointMul.RISCV64.decodeChunk c).any combinedValid) = true := by decide +kernel

theorem child_valid (s : Crypto.RISCV64.CPU) (r : FullImage) :
    ((linkedAt s).bytes r).all
      (fun chunk => ((linkedAt s).decoder r chunk).any combinedValid) = true := by
  cases r with
  | main => exact wrapper_combined
  | mul i => exact BlsG2Mul.Standard.RISCV64.child_valid (mulAnchor s) i
  | neg => dsimp only [linkedAt,decodePoly] <;> decide +kernel
  | fp i => cases i <;> dsimp only [linkedAt,decodeChild] <;> decide +kernel

theorem neg_packed : (BlsG2Neg.riscvInstructions.all
    (fun c => c.size == (if ((c[1]!.toBitVec).append c[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2))) = true := by decide +kernel

theorem wrapper_packed : (Crypto.BlsG2MulNegXImage.riscvInstructions.all
    (fun c => c.size == (if ((c[1]!.toBitVec).append c[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2))) = true := by decide +kernel

theorem image_packed (entry : Crypto.RISCV64.CPU) (r : FullImage) (chunk : Array UInt8)
    (member : chunk ∈ (linkedAt entry).bytes r) : ChunkPacked chunk := by
  cases r with
  | main => exact beq_iff_eq.mp (List.all_eq_true.mp wrapper_packed chunk member)
  | mul i => exact BlsG2Mul.Standard.RISCV64.image_packed (mulAnchor entry) i chunk member
  | neg => exact beq_iff_eq.mp (List.all_eq_true.mp neg_packed chunk member)
  | fp r => exact r.verified.packed chunk member

theorem image_decode (entry : Crypto.RISCV64.CPU) (m : Machine) (r : FullImage)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((linkedAt entry).bytes r).length) :
    ChunkImageDecodeAt callerInstruction ((linkedAt entry).decoder r) ((linkedAt entry).bytes r) m i := by
  cases r with
  | main =>
    apply blsg2mulnegxDecodeAtStarts m profile
    have eq := Option.some.inj blsg2mulnegxDecodeStartsComplete
    rw [← eq]
    exact List.mem_range.mpr inside
  | mul i' => exact BlsG2Mul.Standard.RISCV64.image_decode (mulAnchor entry) m i' profile i inside
  | neg =>
    have cert : ChunkImageDecodeAt polyInstruction polyDecode BlsG2Neg.riscvInstructions m i := by
      apply blsg2negDecodeAtStarts m profile
      rw [show checkedBlsG2NegStarts = List.range BlsG2Neg.riscvInstructions.length by decide +kernel]
      exact List.mem_range.mpr inside
    obtain ⟨width,ast,op,decoded,projected,parsed⟩ := cert
    refine ⟨width,ast,fromPoly op,decoded,caller_of_aes width ast _ (aes_of_poly projected),?_⟩
    change Option.map fromPoly (polyDecode BlsG2Neg.riscvInstructions[i]!) = some (fromPoly op)
    rw [parsed]
    rfl
  | fp r =>
    have cert := r.verified.decode m profile i inside
    obtain ⟨width,ast,op,decoded,projected,parsed⟩ := cert
    refine ⟨width,ast,.core op,decoded,caller_of_aes width ast op projected,?_⟩
    change Option.map Op.core (Crypto.AES128CTR.RISCV64.decodeChunk (r.bytes[i]!)) = some (.core op)
    rw [parsed]
    rfl

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : FullImage) {chunk : Array UInt8} {op : Op}
    (member : chunk ∈ (linkedAt entry).bytes r) (parsed : (linkedAt entry).decoder r chunk = some op) :
    combinedValid op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member

#print axioms child_valid
#print axioms image_packed
#print axioms image_decode
#print axioms image_admissible
end Crypto.BlsG2MulNegX.RISCV64

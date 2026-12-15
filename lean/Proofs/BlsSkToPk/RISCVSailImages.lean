import Proofs.BlsSkToPk.RISCVNativeFrame
import Proofs.RISCV64.Generated.SailBlsSecretKeyDecode
namespace Crypto.BlsSkToPk.RISCV64

open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction)
open Crypto.BlsG1Mul.Standard.RISCV64 (caller_of_aes combinedValid)
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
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


private theorem secret_decoder :
    (BlsSecretKey.RISCV64.instructions.all fun c =>
      decide (Crypto.P256.PointMul.RISCV64.decodeChunk c =
        (Crypto.Poly1305.RISCV64.decodeChunk c).map (fun op => Op.core (.core op)))) = true := by
  decide +kernel

theorem child_valid (s : Crypto.RISCV64.CPU) (r : Part) :
    ((imagesAt s).bytes r).all
      (fun chunk => ((imagesAt s).decoder r chunk).any combinedValid) = true := by
  cases r with
  | main => dsimp only [imagesAt];decide +kernel
  | secret => dsimp only [imagesAt];decide +kernel
  | multiply i => exact BlsG1Mul.Standard.RISCV64.child_valid (mulAnchor s) i

theorem image_decode (entry : Crypto.RISCV64.CPU) (m : Machine) (r : Part)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((imagesAt entry).bytes r).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt entry).decoder r) ((imagesAt entry).bytes r) m i := by
  cases r with
  | main =>
    apply blssktopkDecodeAtStarts m profile
    have eq := Option.some.inj blssktopkDecodeStartsComplete
    rw [← eq]
    exact List.mem_range.mpr inside
  | multiply i => exact BlsG1Mul.Standard.RISCV64.image_decode (mulAnchor entry) m i profile _ inside
  | secret =>
    have hi : i < BlsSecretKey.RISCV64.instructions.length := inside
    have hit : i ∈ checkedBlsSecretKeyStarts := by
      rw [← Option.some.inj blssecretkeyDecodeStartsComplete]
      exact List.mem_range.mpr hi
    obtain ⟨w,ast,op,d,p,q⟩ := blssecretkeyDecodeAtStarts m profile i hit
    refine ⟨w,ast,.core (.core op),d,caller_of_aes w ast _ (aes_of_poly p),?_⟩
    let bs := BlsSecretKey.RISCV64.instructions
    have mem : bs[i]! ∈ bs := by rw [getElem!_pos bs i hi]; exact List.getElem_mem _
    have eq := of_decide_eq_true (List.all_eq_true.mp secret_decoder _ mem)
    change Crypto.P256.PointMul.RISCV64.decodeChunk bs[i]! = _
    rw [eq,q];rfl

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : Part) {chunk : Array UInt8} {op : Op}
    (member : chunk ∈ (imagesAt entry).bytes r) (parsed : (imagesAt entry).decoder r chunk = some op) :
    combinedValid op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member

end Crypto.BlsSkToPk.RISCV64

import Proofs.Secp256k1PointDouble.RISCVField
import Proofs.Ed25519ScalarMul.RISCV64Sail
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailEd25519ScalarAddDecode
import Proofs.RISCV64.Generated.SailSecp256k1ModSubDecode

namespace Crypto.P256.PointLoad.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

private theorem project_core (w : Nat) (ast : instruction) (op : Crypto.Poly1305.RISCV64.Op)
    (projected : polyInstruction (w, ast) = some op) :
    aesInstruction (w, ast) = some (.core op) := by
  unfold aesInstruction
  split
  all_goals first
    | (rw [projected]; rfl)
    | (rename_i shape
       change ast = _ at shape
       subst ast
       change (none : Option Crypto.Poly1305.RISCV64.Op) = some op at projected
       cases projected)

private theorem chunk_core {bytes : List (Array UInt8)} {m : RegisterMachine} {idx : Nat}
    (parsed : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk bytes m idx) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk bytes m idx := by
  obtain ⟨w, ast, op, actual, projected, own⟩ := parsed
  exact ⟨w, ast, .core op, actual, project_core w ast op projected, by
    simp only [Crypto.AES128CTR.RISCV64.decodeChunk, own]
    rfl⟩

export Crypto.Secp256k1.PointDouble.RISCV64 (fieldImage fieldCode field_replay)

inductive Image where
  | parent
  | field (op : FieldOp)

def Image.bytes : Image → List (Array UInt8)
  | .parent => frameImage
  | .field op => fieldImage op

def Image.address (base : Addr) : Image → Addr
  | .parent => base
  | .field op => base + BitVec.ofNat 64 (fieldOffset op)

theorem Image.verified (image : Image) : CheckedSailImage image.bytes := by
  cases image with
  | parent =>
    refine ⟨by decide +kernel, ?_⟩
    intro m profile idx fit
    apply chunk_core
    apply p256pointloadDecodeAtStarts m profile idx
    rw [← Option.some.inj p256pointloadDecodeStartsComplete]
    exact List.mem_range.mpr fit
  | field op =>
    cases op with
    | mul =>
      refine ⟨by decide +kernel, ?_⟩
      intro m profile idx fit
      exact chunk_core (Crypto.Ed25519.ScalarMul.RISCV64.sail_certificate m idx profile fit)
    | add =>
      refine ⟨by decide +kernel, ?_⟩
      intro m profile idx fit
      apply ed25519scalaraddDecodeAtStarts m profile idx
      rw [← Option.some.inj ed25519scalaraddDecodeStartsComplete]
      exact List.mem_range.mpr fit
    | sub =>
      refine ⟨by decide +kernel, ?_⟩
      intro m profile idx fit
      apply secp256k1modsubDecodeAtStarts m profile idx
      rw [← Option.some.inj secp256k1modsubDecodeStartsComplete]
      exact List.mem_range.mpr fit

end Crypto.P256.PointLoad.RISCV64

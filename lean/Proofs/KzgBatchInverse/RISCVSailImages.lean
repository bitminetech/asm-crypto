import Proofs.KzgBatchInverse.RISCVValid
import Proofs.RISCV64.Generated.SailKzgBatchInverseDecode

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.X25519.Invert.RISCV64 (Op instruction valid)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrPow.RISCV64 (Routine sail_certificate)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

set_option maxHeartbeats 10000000 in
private theorem mul_decoder_agreement :
    (Routine.multiply.bytes.all fun bytes =>
      decide (Crypto.Kzg.FrPow.RISCV64.decodeChunk bytes =
        (Crypto.Poly1305.RISCV64.decodeChunk bytes).map
          (fun op => Op.core (Crypto.AES128CTR.RISCV64.Op.core op)))) = true := by
  decide +kernel

private theorem linked_decode (m : Machine) (r : Routine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < r.bytes.length) : ChunkImageDecodeAt instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk r.bytes m i := by
  cases r with
  | power => exact sail_certificate m i profile inside
  | multiply =>
    obtain ⟨width, ast, poly, decoded, projected, parsed⟩ :=
      Crypto.Kzg.FrMul.RISCV64.sail_certificate m i profile inside
    have member : Routine.multiply.bytes[i]! ∈ Routine.multiply.bytes := by
      rw [getElem!_pos Routine.multiply.bytes i inside]
      exact List.getElem_mem inside
    have accepted := of_decide_eq_true (List.all_eq_true.mp mul_decoder_agreement _ member)
    rw [show Crypto.Poly1305.RISCV64.decodeChunk Routine.multiply.bytes[i]! = some poly from parsed] at accepted
    exact ⟨width, ast, .core (.core poly), decoded, by simp only [instruction, projected], accepted⟩

theorem image_decode (entry : Crypto.RISCV64.CPU) (m : Machine) (r : Piece)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((images entry.pc).bytes r).length) :
    ChunkImageDecodeAt instruction ((images entry.pc).decoder r) ((images entry.pc).bytes r) m i := by
  cases r with
  | main =>
    apply kzgbatchinverseDecodeAtStarts m profile
    have eq := Option.some.inj kzgbatchinverseDecodeStartsComplete
    rw [← eq]
    exact List.mem_range.mpr inside
  | inverse =>
    apply kzgfrinversequalifiedDecodeAtStarts m profile
    have eq := Option.some.inj kzgfrinversequalifiedDecodeStartsComplete
    rw [← eq]
    exact List.mem_range.mpr inside
  | child k => exact linked_decode m k i profile inside

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : Piece) {chunk : Array UInt8} {op : Op}
    (member : chunk ∈ (images entry.pc).bytes r) (parsed : (images entry.pc).decoder r chunk = some op) :
    valid op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member

end Crypto.Kzg.BatchInverse.RISCV64

import Models.BlsFp12FrobeniusImage
import Proofs.BlsFp12Frobenius.RISCVProjection

namespace Crypto.RISCV64.SailPort
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off hoff
  rcases List.mem_cons.mp hoff with rfl | hmem
  · exact h
  · exact hs off hmem

private theorem agrees_3c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x3c := by
  sail_decode16 (0x6169#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x3c)

private theorem agrees_3d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x3d := by
  sail_decode16 (0x8082#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x3d)

def blsfp12frobeniusDecodeStarts3 : List Nat := [0x3c, 0x3d]

theorem blsfp12frobeniusDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp12frobeniusDecodeStarts3) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_3c s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_3d s profile) (
      (by simp)))) off h

end Crypto.RISCV64.SailPort

import Models.BlsFp12CyclotomicPowImage
import Proofs.BlsFp12CyclotomicPow.RISCVCode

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

private theorem agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x0 := by
  sail_decode32 (0xd9010113#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x1 := by
  sail_decode32 (0x24113023#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x2 := by
  sail_decode32 (0x24913423#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x3 := by
  sail_decode32 (0x25213823#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x3)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x4 := by
  sail_decode32 (0x25313c23#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x4)

private theorem agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x5 := by
  sail_decode32 (0x27413023#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x5)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x6 := by
  sail_decode16 (0x84b2#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x6)

private theorem agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x7 := by
  sail_decode16 (0x892a#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x7)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x8 := by
  sail_decode32 (0x5b983#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x8)

private theorem agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x9 := by
  sail_decode32 (0x2099e63#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x9)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0xa := by
  sail_decode32 (0x5e97#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0xa)

private theorem agrees_b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0xb := by
  sail_decode32 (0x2d4e8e93#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0xb)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0xc := by
  sail_decode32 (0x38e8e93#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0xc)

def blsfp12cyclotomicpowDecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xa, 0xb, 0xc]

theorem blsfp12cyclotomicpowDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp12cyclotomicpowDecodeStarts0) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_c s profile) (
      (by simp))))))))))))))) off h

end Crypto.RISCV64.SailPort

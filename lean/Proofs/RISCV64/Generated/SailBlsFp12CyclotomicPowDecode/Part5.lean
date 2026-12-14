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

private theorem agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x41 := by
  sail_decode32 (0xfc0a52e3#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x41)

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x42 := by
  sail_decode16 (0x4501#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x42)

private theorem agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x43 := by
  sail_decode32 (0x24013083#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x43)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x44 := by
  sail_decode32 (0x24813483#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x44)

private theorem agrees_45 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x45 := by
  sail_decode32 (0x25013903#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x45)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x46 := by
  sail_decode32 (0x25813983#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x46)

private theorem agrees_47 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x47 := by
  sail_decode32 (0x26013a03#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x47)

private theorem agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x48 := by
  sail_decode32 (0x27010113#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x48)

private theorem agrees_49 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x49 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x49)

def blsfp12cyclotomicpowDecodeStarts5 : List Nat := [0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49]

theorem blsfp12cyclotomicpowDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp12cyclotomicpowDecodeStarts5) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_41 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_42 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_43 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_44 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_45 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_46 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_47 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_48 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_49 s profile) (
      (by simp))))))))))) off h

end Crypto.RISCV64.SailPort

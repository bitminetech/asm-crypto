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

private theorem agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x27 := by
  sail_decode32 (0x29463#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x27)

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x28 := by
  sail_decode16 (0x1a7d#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x29 := by
  sail_decode16 (0xbfdd#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x29)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x2a := by
  sail_decode16 (0x1a7d#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x2a)

private theorem agrees_2b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x2b := by
  sail_decode32 (0x40a4263#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x2b)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x2c := by
  sail_decode16 (0x8526#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x2c)

private theorem agrees_2d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x2d := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x2d)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x2e := by
  sail_decode32 (0xd01ff0ef#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x2e)

private theorem agrees_2f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x2f := by
  sail_decode32 (0x149d2b3#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x2f)

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x30 := by
  sail_decode32 (0x12f293#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x30)

private theorem agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x31 := by
  sail_decode32 (0x28863#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x31)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x32 := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x32)

private theorem agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s 0x33 := by
  sail_decode16 (0x85ca#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions[idx]!) 0x33)

def blsfp12cyclotomicpowDecodeStarts3 : List Nat := [0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33]

theorem blsfp12cyclotomicpowDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp12cyclotomicpowDecodeStarts3) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_27 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_29 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_2a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_2b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_2c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_2d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_2e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_2f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_30 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_31 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_32 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s) (agrees_33 s profile) (
      (by simp))))))))))))))) off h

end Crypto.RISCV64.SailPort

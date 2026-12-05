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

private theorem agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x0 := by
  sail_decode16 (0x7155#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x1 := by
  sail_decode16 (0xf086#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x2 := by
  sail_decode16 (0xf4a2#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x3 := by
  sail_decode16 (0xf8a6#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x3)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x4 := by
  sail_decode16 (0xfcca#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x4)

private theorem agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x5 := by
  sail_decode16 (0xe14e#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x5)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x6 := by
  sail_decode16 (0xe552#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x6)

private theorem agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x7 := by
  sail_decode16 (0xe956#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x7)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x8 := by
  sail_decode16 (0xed5a#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x8)

private theorem agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x9 := by
  sail_decode16 (0xf15e#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x9)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0xa := by
  sail_decode16 (0xf562#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0xa)

private theorem agrees_b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0xb := by
  sail_decode16 (0xf966#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0xb)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0xc := by
  sail_decode16 (0xfd6a#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0xc)

private theorem agrees_d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0xd := by
  sail_decode16 (0xe1ee#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0xd)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0xe := by
  sail_decode16 (0x84aa#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0xe)

private theorem agrees_f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0xf := by
  sail_decode16 (0x892e#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0xf)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x10 := by
  sail_decode32 (0x6997#32) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x10)

private theorem agrees_11 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x11 := by
  sail_decode32 (0x9098993#32) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x11)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x12 := by
  sail_decode16 (0x4a01#16) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x12)

private theorem agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s 0x13 := by
  sail_decode32 (0x6297#32) in s under profile as frobeniusInstruction
    agrees ((fun idx => Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions[idx]!) 0x13)

def blsfp12frobeniusDecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xa, 0xb, 0xc, 0xd, 0xe, 0xf, 0x10, 0x11, 0x12, 0x13]

theorem blsfp12frobeniusDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsfp12frobeniusDecodeStarts0) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_a s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_b s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_c s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_d s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_e s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_f s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_10 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_11 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_12 s profile) (
      agreeCons (P := (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s) (agrees_13 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort

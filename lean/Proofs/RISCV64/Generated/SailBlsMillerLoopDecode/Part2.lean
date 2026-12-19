import Models.BlsMillerLoopImage
import Proofs.BlsMillerLoop.RISCVCode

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

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x28 := by
  sail_decode32 (0x210b8f13#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x29 := by
  sail_decode16 (0x4399#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x29)

private theorem agrees_2a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x2a := by
  sail_decode32 (0xf3023#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x2a)

private theorem agrees_2b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x2b := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x2b)

private theorem agrees_2c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x2c := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x2c)

private theorem agrees_2d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x2d := by
  sail_decode32 (0xfe039ce3#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x2d)

private theorem agrees_2e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x2e := by
  sail_decode32 (0x240b8b93#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x2e)

private theorem agrees_2f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x2f := by
  sail_decode16 (0x1c7d#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x2f)

private theorem agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x30 := by
  sail_decode32 (0xfa0c15e3#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x30)

private theorem agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x31 := by
  sail_decode32 (0x5e97#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x31)

private theorem agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x32 := by
  sail_decode32 (0xaf6e8e93#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x32)

private theorem agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x33 := by
  sail_decode32 (0x38e8e93#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x33)

private theorem agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x34 := by
  sail_decode16 (0x8f26#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x34)

private theorem agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x35 := by
  sail_decode16 (0x4399#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x35)

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x36 := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x36)

private theorem agrees_37 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x37 := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x37)

private theorem agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x38 := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x38)

private theorem agrees_39 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x39 := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x39)

private theorem agrees_3a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x3a := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x3a)

private theorem agrees_3b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x3b := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x3b)

def blsmillerloopDecodeStarts2 : List Nat := [0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b]

theorem blsmillerloopDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsmillerloopDecodeStarts2) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_29 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_2a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_2b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_2c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_2d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_2e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_2f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_30 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_31 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_32 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_33 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_34 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_35 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_36 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_37 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_38 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_39 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_3a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_3b s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort

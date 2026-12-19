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

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x64 := by
  sail_decode32 (0x931ff0ef#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x64)

private theorem agrees_65 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x65 := by
  sail_decode32 (0x120a0e93#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x65)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x66 := by
  sail_decode16 (0x8f26#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x66)

private theorem agrees_67 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x67 := by
  sail_decode32 (0x4800393#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x67)

private theorem agrees_68 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x68 := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x68)

private theorem agrees_69 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x69 := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x69)

private theorem agrees_6a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x6a := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x6a)

private theorem agrees_6b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x6b := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x6b)

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x6c := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x6c)

private theorem agrees_6d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x6d := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x6d)

private theorem agrees_6e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x6e := by
  sail_decode32 (0x240b8b93#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x6e)

private theorem agrees_6f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x6f := by
  sail_decode16 (0x1c7d#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x6f)

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x70 := by
  sail_decode32 (0xfa0c19e3#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x70)

private theorem agrees_71 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x71 := by
  sail_decode32 (0xc9863#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x71)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x72 := by
  sail_decode32 (0x16adcb3#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x72)

private theorem agrees_73 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x73 := by
  sail_decode32 (0x1cfc93#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x73)

private theorem agrees_74 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x74 := by
  sail_decode32 (0xf80c9fe3#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x74)

private theorem agrees_75 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x75 := by
  sail_decode16 (0x1b7d#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x75)

private theorem agrees_76 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x76 := by
  sail_decode32 (0xb4363#32) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x76)

private theorem agrees_77 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s 0x77 := by
  sail_decode16 (0xb7a5#16) in s under profile as Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction
    agrees ((fun idx => Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions[idx]!) 0x77)

def blsmillerloopDecodeStarts5 : List Nat := [0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77]

theorem blsmillerloopDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsmillerloopDecodeStarts5) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_64 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_65 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_66 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_67 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_68 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_69 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_6a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_6b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_6c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_6d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_6e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_6f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_70 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_71 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_72 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_73 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_74 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_75 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_76 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsMillerLoop.RISCV64.decodeChunk Crypto.BlsMillerLoop.Image.riscvInstructions) s) (agrees_77 s profile) (
      (by simp)))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort

import Models.RISCV64SailDecodeAES
import Models.BlsMillerDoubleImage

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

private theorem agrees_8c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s 0x8c := by
  sail_decode32 (0xfe0399e3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions[idx]!) 0x8c)

private theorem agrees_8d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s 0x8d := by
  sail_decode16 (0x4501#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions[idx]!) 0x8d)

private theorem agrees_8e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s 0x8e := by
  sail_decode32 (0x30013083#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions[idx]!) 0x8e)

private theorem agrees_8f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s 0x8f := by
  sail_decode32 (0x30813483#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions[idx]!) 0x8f)

private theorem agrees_90 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s 0x90 := by
  sail_decode32 (0x31013903#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions[idx]!) 0x90)

private theorem agrees_91 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s 0x91 := by
  sail_decode32 (0x31813983#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions[idx]!) 0x91)

private theorem agrees_92 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s 0x92 := by
  sail_decode32 (0x32013a03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions[idx]!) 0x92)

private theorem agrees_93 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s 0x93 := by
  sail_decode32 (0x33010113#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions[idx]!) 0x93)

private theorem agrees_94 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s 0x94 := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions[idx]!) 0x94)

def blsmillerdoubleDecodeStarts7 : List Nat := [0x8c, 0x8d, 0x8e, 0x8f, 0x90, 0x91, 0x92, 0x93, 0x94]

theorem blsmillerdoubleDecodePart7 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blsmillerdoubleDecodeStarts7) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s) (agrees_8c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s) (agrees_8d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s) (agrees_8e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s) (agrees_8f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s) (agrees_90 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s) (agrees_91 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s) (agrees_92 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s) (agrees_93 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsMillerDouble.Image.riscvInstructions) s) (agrees_94 s profile) (
      (by simp))))))))))) off h

end Crypto.RISCV64.SailPort

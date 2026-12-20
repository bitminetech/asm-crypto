import Models.KzgVerifyBlobKzgProofImage
import Models.RISCV64SailDecodeAES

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

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s 0x78 := by
  sail_decode16 (0x7ac2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions[idx]!) 0x78)

private theorem agrees_79 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s 0x79 := by
  sail_decode16 (0x7b62#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions[idx]!) 0x79)

private theorem agrees_7a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s 0x7a := by
  sail_decode16 (0x6b86#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions[idx]!) 0x7a)

private theorem agrees_7b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s 0x7b := by
  sail_decode16 (0x6c26#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions[idx]!) 0x7b)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s 0x7c := by
  sail_decode16 (0x6cc6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions[idx]!) 0x7c)

private theorem agrees_7d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s 0x7d := by
  sail_decode16 (0x6d66#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions[idx]!) 0x7d)

private theorem agrees_7e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s 0x7e := by
  sail_decode16 (0x7d86#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions[idx]!) 0x7e)

private theorem agrees_7f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s 0x7f := by
  sail_decode16 (0x6165#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions[idx]!) 0x7f)

private theorem agrees_80 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s 0x80 := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions[idx]!) 0x80)

def kzgverifyblobkzgproofDecodeStarts6 : List Nat := [0x78, 0x79, 0x7a, 0x7b, 0x7c, 0x7d, 0x7e, 0x7f, 0x80]

theorem kzgverifyblobkzgproofDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgverifyblobkzgproofDecodeStarts6) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s) (agrees_78 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s) (agrees_79 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s) (agrees_7a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s) (agrees_7b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s) (agrees_7c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s) (agrees_7d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s) (agrees_7e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s) (agrees_7f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s) (agrees_80 s profile) (
      (by simp))))))))))) off h

end Crypto.RISCV64.SailPort

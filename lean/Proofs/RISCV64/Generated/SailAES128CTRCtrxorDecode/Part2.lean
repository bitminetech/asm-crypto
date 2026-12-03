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

private theorem agrees_96 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s 0x96 := by
  sail_decode16 (0x6b8a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions[idx]!) 0x96)

private theorem agrees_97 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s 0x97 := by
  sail_decode16 (0x6c2a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions[idx]!) 0x97)

private theorem agrees_98 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s 0x98 := by
  sail_decode16 (0x6cca#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions[idx]!) 0x98)

private theorem agrees_99 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s 0x99 := by
  sail_decode16 (0x6d6a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions[idx]!) 0x99)

private theorem agrees_9a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s 0x9a := by
  sail_decode16 (0x7d8a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions[idx]!) 0x9a)

private theorem agrees_9b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s 0x9b := by
  sail_decode16 (0x614d#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions[idx]!) 0x9b)

private theorem agrees_9c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s 0x9c := by
  sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions[idx]!) 0x9c)

def aes128ctrctrxorDecodeStarts2 : List Nat := [0x96, 0x97, 0x98, 0x99, 0x9a, 0x9b, 0x9c]

theorem aes128ctrctrxorDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ aes128ctrctrxorDecodeStarts2) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s) (agrees_96 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s) (agrees_97 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s) (agrees_98 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s) (agrees_99 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s) (agrees_9a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s) (agrees_9b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s) (agrees_9c s profile) (
      (by simp))))))))) off h

end Crypto.RISCV64.SailPort

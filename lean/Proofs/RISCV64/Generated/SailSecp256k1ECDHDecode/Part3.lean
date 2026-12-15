import Proofs.Secp256k1ECDH.Code
import Models.Secp256k1ECDHImage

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

private theorem agrees_e1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s 0xe1 := by
  sail_decode16 (0x6ad6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions[idx]!) 0xe1)

private theorem agrees_e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s 0xe2 := by
  sail_decode16 (0x6b76#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions[idx]!) 0xe2)

private theorem agrees_e3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s 0xe3 := by
  sail_decode16 (0x7b96#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions[idx]!) 0xe3)

private theorem agrees_e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s 0xe4 := by
  sail_decode16 (0x7c36#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions[idx]!) 0xe4)

private theorem agrees_e5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s 0xe5 := by
  sail_decode16 (0x7cd6#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions[idx]!) 0xe5)

private theorem agrees_e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s 0xe6 := by
  sail_decode16 (0x7d76#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions[idx]!) 0xe6)

private theorem agrees_e7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s 0xe7 := by
  sail_decode16 (0x6d9a#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions[idx]!) 0xe7)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s 0xe8 := by
  sail_decode16 (0x6159#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions[idx]!) 0xe8)

private theorem agrees_e9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s 0xe9 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.callerInstruction
    agrees ((fun idx => Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions[idx]!) 0xe9)

def secp256k1ecdhDecodeStarts3 : List Nat := [0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9]

theorem secp256k1ecdhDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1ecdhDecodeStarts3) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s) (agrees_e1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s) (agrees_e2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s) (agrees_e3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s) (agrees_e4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s) (agrees_e5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s) (agrees_e6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s) (agrees_e7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s) (agrees_e8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s) (agrees_e9 s profile) (
      (by simp))))))))))) off h

end Crypto.RISCV64.SailPort

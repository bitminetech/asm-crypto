import Models.RISCV64SailDecodePoly
import Models.Ed25519PublicKeyEntryImage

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

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x1c := by
  sail_decode16 (0x642e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x1c)

private theorem agrees_1d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x1d := by
  sail_decode16 (0x64ce#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x1d)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x1e := by
  sail_decode16 (0x696e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x1e)

private theorem agrees_1f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x1f := by
  sail_decode16 (0x798e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x1f)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x20 := by
  sail_decode16 (0x7a2e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x20)

private theorem agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x21 := by
  sail_decode16 (0x7ace#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x21)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x22 := by
  sail_decode16 (0x7b6e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x22)

private theorem agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x23 := by
  sail_decode16 (0x6b92#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x23)

private theorem agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x24 := by
  sail_decode16 (0x6c32#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x24)

private theorem agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x25 := by
  sail_decode16 (0x6cd2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x25)

private theorem agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x26 := by
  sail_decode16 (0x6d72#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x26)

private theorem agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x27 := by
  sail_decode16 (0x7d92#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x27)

private theorem agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x28 := by
  sail_decode16 (0x6155#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s 0x29 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions[idx]!) 0x29)

def ed25519publickeyabiDecodeStarts2 : List Nat := [0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29]

theorem ed25519publickeyabiDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519publickeyabiDecodeStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_1c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_1d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_1e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_1f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_20 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_21 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_22 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_23 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_24 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_25 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_26 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_27 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s) (agrees_29 s profile) (
      (by simp)))))))))))))))) off h

end Crypto.RISCV64.SailPort

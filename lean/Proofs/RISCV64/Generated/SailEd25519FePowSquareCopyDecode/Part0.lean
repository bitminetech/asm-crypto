import Models.RISCV64SailDecodePoly
import Models.Ed25519FePowImage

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s 0x0 := by
  sail_decode16 (0x6286#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s 0x1 := by
  sail_decode16 (0xf016#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s 0x2 := by
  sail_decode16 (0x62a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s 0x3 := by
  sail_decode16 (0xf416#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)[idx]!) 0x3)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s 0x4 := by
  sail_decode16 (0x62c6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)[idx]!) 0x4)

private theorem agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s 0x5 := by
  sail_decode16 (0xf816#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)[idx]!) 0x5)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s 0x6 := by
  sail_decode16 (0x62e6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)[idx]!) 0x6)

private theorem agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s 0x7 := by
  sail_decode16 (0xfc16#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)[idx]!) 0x7)

def ed25519fepowsquarecopyDecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7]

theorem ed25519fepowsquarecopyDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519fepowsquarecopyDecodeStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s) (agrees_3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s) (agrees_4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s) (agrees_5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s) (agrees_6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s) (agrees_7 s profile) (
      (by simp)))))))))) off h

end Crypto.RISCV64.SailPort

import Proofs.Ed25519PublicKey.RISCV64PointCoreImages
import Models.RISCV64SailDecodePoly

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x0 := by
  sail_decode16 (0x609a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x1 := by
  sail_decode16 (0x643a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x2 := by
  sail_decode16 (0x64da#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x3 := by
  sail_decode16 (0x697a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x3)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x4 := by
  sail_decode16 (0x799a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x4)

private theorem agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x5 := by
  sail_decode16 (0x7a3a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x5)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x6 := by
  sail_decode16 (0x7ada#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x6)

private theorem agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x7 := by
  sail_decode16 (0x7b7a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x7)

private theorem agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x8 := by
  sail_decode16 (0x6b9e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x8)

private theorem agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0x9 := by
  sail_decode16 (0x6c3e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0x9)

private theorem agrees_a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0xa := by
  sail_decode16 (0x6cde#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0xa)

private theorem agrees_b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0xb := by
  sail_decode16 (0x6d7e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0xb)

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0xc := by
  sail_decode16 (0x7d9e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0xc)

private theorem agrees_d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0xd := by
  sail_decode16 (0x617d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0xd)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s 0xe := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)[idx]!) 0xe)

def ed25519pointdoublereturnDecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xa, 0xb, 0xc, 0xd, 0xe]

theorem ed25519pointdoublereturnDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519pointdoublereturnDecodeStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s) (agrees_e s profile) (
      (by simp))))))))))))))))) off h

end Crypto.RISCV64.SailPort

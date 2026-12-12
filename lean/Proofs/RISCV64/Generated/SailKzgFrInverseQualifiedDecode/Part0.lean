import Models.KzgFrInverseQualifiedImage
import Proofs.KzgFrPow.RISCVLinkedCode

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s 0x0 := by
  sail_decode16 (0x862e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s 0x1 := by
  sail_decode32 (0x4597#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s 0x2 := by
  sail_decode32 (0x3b858593#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s 0x3 := by
  sail_decode16 (0xbdc5#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix[idx]!) 0x3)

def kzgfrinversequalifiedDecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3]

theorem kzgfrinversequalifiedDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfrinversequalifiedDecodeStarts0) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrInverse.Qualified.riscvPrefix) s) (agrees_3 s profile) (
      (by simp)))))) off h

end Crypto.RISCV64.SailPort

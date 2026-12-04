import Models.KzgFrCanonicalImage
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

private theorem agrees_c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0xc := by
  sail_decode16 (0xfcea#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0xc)

private theorem agrees_d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0xd := by
  sail_decode16 (0xe16e#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0xd)

private theorem agrees_e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0xe := by
  sail_decode16 (0x4285#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0xe)

private theorem agrees_f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0xf := by
  sail_decode16 (0xe016#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0xf)

private theorem agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x10 := by
  sail_decode16 (0xe402#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x10)

private theorem agrees_11 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x11 := by
  sail_decode16 (0xe802#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x11)

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x12 := by
  sail_decode16 (0xec02#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x12)

private theorem agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x13 := by
  sail_decode16 (0x860a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x13)

private theorem agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x14 := by
  sail_decode32 (0xb08ff0ef#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x14)

private theorem agrees_15 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x15 := by
  sail_decode16 (0x7082#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x15)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x16 := by
  sail_decode16 (0x7422#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x16)

private theorem agrees_17 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x17 := by
  sail_decode16 (0x74c2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x17)

def kzgfrcanonicalDecodeStarts1 : List Nat := [0xc, 0xd, 0xe, 0xf, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]

theorem kzgfrcanonicalDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfrcanonicalDecodeStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_10 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_11 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_12 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_13 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_14 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_15 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_16 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_17 s profile) (
      (by simp)))))))))))))) off h

end Crypto.RISCV64.SailPort

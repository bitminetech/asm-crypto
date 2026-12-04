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

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x18 := by
  sail_decode16 (0x7962#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x18)

private theorem agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x19 := by
  sail_decode16 (0x6986#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x19)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x1a := by
  sail_decode16 (0x6a26#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x1a)

private theorem agrees_1b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x1b := by
  sail_decode16 (0x6ac6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x1b)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x1c := by
  sail_decode16 (0x6b66#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x1c)

private theorem agrees_1d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x1d := by
  sail_decode16 (0x7b86#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x1d)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x1e := by
  sail_decode16 (0x7c26#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x1e)

private theorem agrees_1f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x1f := by
  sail_decode16 (0x7cc6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x1f)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x20 := by
  sail_decode16 (0x7d66#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x20)

private theorem agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x21 := by
  sail_decode16 (0x6d8a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x21)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x22 := by
  sail_decode16 (0x6149#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x22)

private theorem agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s 0x23 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions[i]!) 0x23)

def kzgfrcanonicalDecodeStarts2 : List Nat := [0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23]

theorem kzgfrcanonicalDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfrcanonicalDecodeStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_18 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_19 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_1a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_1b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_1c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_1d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_1e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_1f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_20 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_21 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_22 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s) (agrees_23 s profile) (
      (by simp)))))))))))))) off h

end Crypto.RISCV64.SailPort

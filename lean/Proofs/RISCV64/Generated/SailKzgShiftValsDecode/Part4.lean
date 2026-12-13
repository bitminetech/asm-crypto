import Models.KzgShiftValsImage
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

private theorem agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x40 := by
  sail_decode16 (0x6966#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x40)

private theorem agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x41 := by
  sail_decode16 (0x7986#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x41)

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x42 := by
  sail_decode16 (0x7a26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x42)

private theorem agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x43 := by
  sail_decode16 (0x7ac6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x43)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x44 := by
  sail_decode16 (0x7b66#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x44)

private theorem agrees_45 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x45 := by
  sail_decode16 (0x6b8a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x45)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x46 := by
  sail_decode16 (0x6c2a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x46)

private theorem agrees_47 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x47 := by
  sail_decode16 (0x6cca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x47)

private theorem agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x48 := by
  sail_decode16 (0x6d6a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x48)

private theorem agrees_49 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x49 := by
  sail_decode16 (0x7d8a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x49)

private theorem agrees_4a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x4a := by
  sail_decode16 (0x614d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x4a)

private theorem agrees_4b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s 0x4b := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions[idx]!) 0x4b)

def kzgshiftvalsDecodeStarts4 : List Nat := [0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b]

theorem kzgshiftvalsDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgshiftvalsDecodeStarts4) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_40 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_41 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_42 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_43 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_44 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_45 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_46 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_47 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_48 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_49 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_4a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s) (agrees_4b s profile) (
      (by simp)))))))))))))) off h

end Crypto.RISCV64.SailPort

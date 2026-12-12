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

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions) s 0x60 := by
  sail_decode16 (0x6d8e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions[idx]!) 0x60)

private theorem agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions) s 0x61 := by
  sail_decode16 (0x6169#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions[idx]!) 0x61)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions) s 0x62 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun idx => Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions[idx]!) 0x62)

def kzgfrpowDecodeStarts6 : List Nat := [0x60, 0x61, 0x62]

theorem kzgfrpowDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgfrpowDecodeStarts6) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions) s) (agrees_60 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions) s) (agrees_61 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions) s) (agrees_62 s profile) (
      (by simp))))) off h

end Crypto.RISCV64.SailPort

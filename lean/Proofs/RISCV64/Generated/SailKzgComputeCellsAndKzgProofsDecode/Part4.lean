import Proofs.KzgComputeCellsAndKzgProofs.RISCVCode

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s 0x40 := by
  sail_decode16 (0x7b62#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions[idx]!) 0x40)

private theorem agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s 0x41 := by
  sail_decode16 (0x6b86#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions[idx]!) 0x41)

private theorem agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s 0x42 := by
  sail_decode16 (0x6c26#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions[idx]!) 0x42)

private theorem agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s 0x43 := by
  sail_decode16 (0x6cc6#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions[idx]!) 0x43)

private theorem agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s 0x44 := by
  sail_decode16 (0x6d66#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions[idx]!) 0x44)

private theorem agrees_45 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s 0x45 := by
  sail_decode16 (0x7d86#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions[idx]!) 0x45)

private theorem agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s 0x46 := by
  sail_decode16 (0x6165#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions[idx]!) 0x46)

private theorem agrees_47 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s 0x47 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions[idx]!) 0x47)

def kzgcomputecellsandkzgproofsDecodeStarts4 : List Nat := [0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47]

theorem kzgcomputecellsandkzgproofsDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgcomputecellsandkzgproofsDecodeStarts4) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s) (agrees_40 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s) (agrees_41 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s) (agrees_42 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s) (agrees_43 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s) (agrees_44 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s) (agrees_45 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s) (agrees_46 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s) (agrees_47 s profile) (
      (by simp)))))))))) off h

end Crypto.RISCV64.SailPort

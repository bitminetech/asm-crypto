import Proofs.KzgBlobToKzgCommitment.RISCVCode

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

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions) s 0x50 := by
  sail_decode16 (0x7d86#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions[idx]!) 0x50)

private theorem agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions) s 0x51 := by
  sail_decode16 (0x6165#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions[idx]!) 0x51)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions) s 0x52 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection
    agrees ((fun idx => Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions[idx]!) 0x52)

def kzgblobtokzgcommitmentDecodeStarts5 : List Nat := [0x50, 0x51, 0x52]

theorem kzgblobtokzgcommitmentDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgblobtokzgcommitmentDecodeStarts5) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions) s) (agrees_50 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions) s) (agrees_51 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions) s) (agrees_52 s profile) (
      (by simp))))) off h

end Crypto.RISCV64.SailPort

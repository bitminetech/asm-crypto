import Proofs.SHA512Block.RISCV64SeedCopy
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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedCopyGuardImage) s 0x0 := by
  sail_decode32 (0x30a63#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedCopyGuardImage[idx]!) 0x0)

def sha512seedcopyguardDecodeStarts0 : List Nat := [0x0]

theorem sha512seedcopyguardDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ sha512seedcopyguardDecodeStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedCopyGuardImage) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedCopyGuardImage) s) (agrees_0 s profile) (
      (by simp))) off h

end Crypto.RISCV64.SailPort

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 55).take 1)) s 0x0 := by
  sail_decode16 (0x4501#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 55).take 1)[idx]!) 0x0)

def ed25519fepowstatusDecodeStarts0 : List Nat := [0x0]

theorem ed25519fepowstatusDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519fepowstatusDecodeStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 55).take 1)) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 55).take 1)) s) (agrees_0 s profile) (
      (by simp))) off h

end Crypto.RISCV64.SailPort

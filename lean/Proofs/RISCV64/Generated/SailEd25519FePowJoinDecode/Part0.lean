import Proofs.Ed25519FePow.RISCV64Code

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.FePow.RISCV64.joinInstruction Crypto.Ed25519.FePow.RISCV64.decodeJoin ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 45).take 1)) s 0x0 := by
  sail_decode16 (0xa809#16) in s under profile as Crypto.Ed25519.FePow.RISCV64.joinInstruction
    agrees ((fun idx => Crypto.Ed25519.FePow.RISCV64.decodeJoin ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 45).take 1)[idx]!) 0x0)

def ed25519fepowjoinDecodeStarts0 : List Nat := [0x0]

theorem ed25519fepowjoinDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519fepowjoinDecodeStarts0) : (ChunkImageDecodeAt Crypto.Ed25519.FePow.RISCV64.joinInstruction Crypto.Ed25519.FePow.RISCV64.decodeJoin ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 45).take 1)) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.FePow.RISCV64.joinInstruction Crypto.Ed25519.FePow.RISCV64.decodeJoin ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 45).take 1)) s) (agrees_0 s profile) (
      (by simp))) off h

end Crypto.RISCV64.SailPort

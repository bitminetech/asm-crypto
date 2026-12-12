import Proofs.Ed25519PublicKey.RISCV64NativeCode
import Proofs.Ed25519Hash.RISCV64Image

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

private theorem agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.Hash.RISCV64.unixImage) s 0x36 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.Hash.RISCV64.unixImage[idx]!) 0x36)

def ed25519hashDecodeStarts3 : List Nat := [0x36]

theorem ed25519hashDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519hashDecodeStarts3) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.Hash.RISCV64.unixImage) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.Hash.RISCV64.unixImage) s) (agrees_36 s profile) (
      (by simp))) off h

end Crypto.RISCV64.SailPort

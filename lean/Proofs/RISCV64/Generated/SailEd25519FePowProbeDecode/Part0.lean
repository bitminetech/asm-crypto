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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s 0x0 := by
  sail_decode32 (0x64d293#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s 0x1 := by
  sail_decode16 (0x28e#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s 0x2 := by
  sail_decode16 (0x92ca#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s 0x3 := by
  sail_decode32 (0x2b283#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)[idx]!) 0x3)

private theorem agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s 0x4 := by
  sail_decode32 (0x92d2b3#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)[idx]!) 0x4)

private theorem agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s 0x5 := by
  sail_decode32 (0x12f293#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)[idx]!) 0x5)

private theorem agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s 0x6 := by
  sail_decode32 (0x28863#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)[idx]!) 0x6)

def ed25519fepowprobeDecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6]

theorem ed25519fepowprobeDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519fepowprobeDecodeStarts0) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s) (agrees_3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s) (agrees_4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s) (agrees_5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s) (agrees_6 s profile) (
      (by simp))))))))) off h

end Crypto.RISCV64.SailPort

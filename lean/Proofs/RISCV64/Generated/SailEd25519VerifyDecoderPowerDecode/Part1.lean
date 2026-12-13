import Proofs.Ed25519PublicKey.RISCV64NativeCode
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

private theorem agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x12 := by
  sail_decode32 (0x853283#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x12)

private theorem agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x13 := by
  sail_decode16 (0xe416#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x13)

private theorem agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x14 := by
  sail_decode32 (0x1053283#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x14)

private theorem agrees_15 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x15 := by
  sail_decode16 (0xe816#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x15)

private theorem agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x16 := by
  sail_decode32 (0x1853283#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x16)

private theorem agrees_17 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x17 := by
  sail_decode16 (0xec16#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x17)

private theorem agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x18 := by
  sail_decode16 (0x4285#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x18)

private theorem agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x19 := by
  sail_decode16 (0xf016#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x19)

private theorem agrees_1a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x1a := by
  sail_decode16 (0xf402#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x1a)

private theorem agrees_1b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x1b := by
  sail_decode16 (0xf802#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x1b)

private theorem agrees_1c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x1c := by
  sail_decode16 (0xfc02#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x1c)

private theorem agrees_1d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x1d := by
  sail_decode32 (0xfe00493#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x1d)

private theorem agrees_1e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x1e := by
  sail_decode16 (0x90#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x1e)

private theorem agrees_1f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x1f := by
  sail_decode16 (0x1008#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x1f)

private theorem agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x20 := by
  sail_decode16 (0x100c#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x20)

private theorem agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x21 := by
  sail_decode32 (0x144000ef#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x21)

private theorem agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x22 := by
  sail_decode32 (0x64d293#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x22)

private theorem agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s 0x23 := by
  sail_decode16 (0x28e#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions[idx]!) 0x23)

def ed25519verifydecoderpowerDecodeStarts1 : List Nat := [0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23]

theorem ed25519verifydecoderpowerDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519verifydecoderpowerDecodeStarts1) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_12 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_13 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_14 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_15 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_16 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_17 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_18 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_19 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_1a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_1b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_1c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_1d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_1e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_1f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_20 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_21 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_22 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.FePow.RISCV64.instructions) s) (agrees_23 s profile) (
      (by simp)))))))))))))))))))) off h

end Crypto.RISCV64.SailPort

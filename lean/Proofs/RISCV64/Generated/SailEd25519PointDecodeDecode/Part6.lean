import Proofs.Ed25519PublicKey.RISCV64NativeCode
import Models.Ed25519PointDecodeImage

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

private theorem agrees_6c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x6c := by
  sail_decode16 (0x210#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x6c)

private theorem agrees_6d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x6d := by
  sail_decode32 (0x618000ef#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x6d)

private theorem agrees_6e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x6e := by
  sail_decode16 (0x208#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x6e)

private theorem agrees_6f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x6f := by
  sail_decode16 (0x18c#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x6f)

private theorem agrees_70 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x70 := by
  sail_decode32 (0x200000ef#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x70)

private theorem agrees_71 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x71 := by
  sail_decode32 (0x2010913#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x71)

private theorem agrees_72 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x72 := by
  sail_decode16 (0x728e#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x72)

private theorem agrees_73 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x73 := by
  sail_decode16 (0x638a#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x73)

private theorem agrees_74 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x74 := by
  sail_decode32 (0x72c2b3#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x74)

private theorem agrees_75 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x75 := by
  sail_decode16 (0x732e#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x75)

private theorem agrees_76 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x76 := by
  sail_decode16 (0x63aa#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x76)

private theorem agrees_77 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x77 := by
  sail_decode32 (0x734333#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x77)

private theorem agrees_78 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x78 := by
  sail_decode32 (0x62e2b3#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x78)

private theorem agrees_79 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x79 := by
  sail_decode16 (0x734e#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x79)

private theorem agrees_7a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x7a := by
  sail_decode16 (0x63ca#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x7a)

private theorem agrees_7b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x7b := by
  sail_decode32 (0x734333#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x7b)

private theorem agrees_7c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x7c := by
  sail_decode32 (0x62e2b3#32) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x7c)

private theorem agrees_7d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s 0x7d := by
  sail_decode16 (0x736e#16) in s under profile as Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
    agrees ((fun idx => Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions[idx]!) 0x7d)

def ed25519pointdecodeDecodeStarts6 : List Nat := [0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x7b, 0x7c, 0x7d]

theorem ed25519pointdecodeDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519pointdecodeDecodeStarts6) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_6c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_6d s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_6e s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_6f s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_70 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_71 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_72 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_73 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_74 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_75 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_76 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_77 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_78 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_79 s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_7a s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_7b s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_7c s profile) (
      agreeCons (P := (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s) (agrees_7d s profile) (
      (by simp)))))))))))))))))))) off h

end Crypto.RISCV64.SailPort

import Models.RISCV64SailDecodePoly
import Models.BlsSecretKeyImage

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

private theorem agrees_4e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x4e := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x4e)

private theorem agrees_4f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x4f := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x4f)

private theorem agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x50 := by
  sail_decode32 (0x554f83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x50)

private theorem agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x51 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x51)

private theorem agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x52 := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x52)

private theorem agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x53 := by
  sail_decode32 (0x654f83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x53)

private theorem agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x54 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x54)

private theorem agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x55 := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x55)

private theorem agrees_56 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x56 := by
  sail_decode32 (0x754f83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x56)

private theorem agrees_57 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x57 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x57)

private theorem agrees_58 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x58 := by
  sail_decode32 (0xd662b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x58)

private theorem agrees_59 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x59 := by
  sail_decode32 (0xf76333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x59)

private theorem agrees_5a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x5a := by
  sail_decode32 (0x62ef33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x5a)

private theorem agrees_5b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x5b := by
  sail_decode32 (0x1e03f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x5b)

private theorem agrees_5c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x5c := by
  sail_decode32 (0x6e97#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x5c)

private theorem agrees_5d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x5d := by
  sail_decode32 (0x578e8e93#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x5d)

private theorem agrees_5e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x5e := by
  sail_decode16 (0x4281#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x5e)

private theorem agrees_5f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x5f := by
  sail_decode32 (0xeb303#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x5f)

private theorem agrees_60 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x60 := by
  sail_decode32 (0x6633b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x60)

private theorem agrees_61 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x61 := by
  sail_decode32 (0x40660e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x61)

private theorem agrees_62 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x62 := by
  sail_decode32 (0x5e3e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x62)

private theorem agrees_63 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x63 := by
  sail_decode32 (0x1c3e2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x63)

private theorem agrees_64 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x64 := by
  sail_decode32 (0x8eb303#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x64)

private theorem agrees_65 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x65 := by
  sail_decode32 (0x66b3b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x65)

private theorem agrees_66 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x66 := by
  sail_decode32 (0x40668e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x66)

private theorem agrees_67 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s 0x67 := by
  sail_decode32 (0x5e3e33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions[idx]!) 0x67)

def blssecretkeyDecodeStarts3 : List Nat := [0x4e, 0x4f, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67]

theorem blssecretkeyDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ blssecretkeyDecodeStarts3) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_4e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_4f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_50 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_51 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_52 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_53 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_54 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_55 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_56 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_57 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_58 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_59 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_5a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_5b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_5c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_5d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_5e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_5f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_60 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_61 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_62 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_63 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_64 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_65 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_66 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s) (agrees_67 s profile) (
      (by simp)))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort

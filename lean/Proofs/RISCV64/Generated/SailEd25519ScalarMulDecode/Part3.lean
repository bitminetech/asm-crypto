import Models.RISCV64SailDecodePoly
import Models.Ed25519ScalarMulImage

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

private theorem agrees_e1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xe1 := by
  sail_decode32 (0x2943933#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xe1)

private theorem agrees_e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xe2 := by
  sail_decode32 (0x29404b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xe2)

private theorem agrees_e3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xe3 := by
  sail_decode16 (0x92a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xe3)

private theorem agrees_e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xe4 := by
  sail_decode32 (0x92b4b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xe4)

private theorem agrees_e5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xe5 := by
  sail_decode16 (0x92ce#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xe5)

private theorem agrees_e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xe6 := by
  sail_decode32 (0x132b9b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xe6)

private theorem agrees_e7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xe7 := by
  sail_decode16 (0x99a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xe7)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xe8 := by
  sail_decode16 (0x99ca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xe8)

private theorem agrees_e9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xe9 := by
  sail_decode16 (0x6684#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xe9)

private theorem agrees_ea (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xea := by
  sail_decode32 (0x2943933#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xea)

private theorem agrees_eb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xeb := by
  sail_decode32 (0x29404b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xeb)

private theorem agrees_ec (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xec := by
  sail_decode16 (0x9326#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xec)

private theorem agrees_ed (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xed := by
  sail_decode32 (0x9334b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xed)

private theorem agrees_ee (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xee := by
  sail_decode16 (0x934e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xee)

private theorem agrees_ef (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xef := by
  sail_decode32 (0x13339b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xef)

private theorem agrees_f0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf0 := by
  sail_decode16 (0x99a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf0)

private theorem agrees_f1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf1 := by
  sail_decode16 (0x99ca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf1)

private theorem agrees_f2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf2 := by
  sail_decode16 (0x6a84#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf2)

private theorem agrees_f3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf3 := by
  sail_decode32 (0x2943933#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf3)

private theorem agrees_f4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf4 := by
  sail_decode32 (0x29404b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf4)

private theorem agrees_f5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf5 := by
  sail_decode16 (0x93a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf5)

private theorem agrees_f6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf6 := by
  sail_decode32 (0x93b4b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf6)

private theorem agrees_f7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf7 := by
  sail_decode16 (0x93ce#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf7)

private theorem agrees_f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf8 := by
  sail_decode32 (0x133b9b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf8)

private theorem agrees_f9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xf9 := by
  sail_decode16 (0x99a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xf9)

private theorem agrees_fa (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xfa := by
  sail_decode16 (0x99ca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xfa)

private theorem agrees_fb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xfb := by
  sail_decode16 (0x6e84#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xfb)

private theorem agrees_fc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xfc := by
  sail_decode32 (0x2943933#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xfc)

private theorem agrees_fd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xfd := by
  sail_decode32 (0x29404b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xfd)

private theorem agrees_fe (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xfe := by
  sail_decode16 (0x9e26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xfe)

private theorem agrees_ff (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0xff := by
  sail_decode32 (0x9e34b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0xff)

private theorem agrees_100 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x100 := by
  sail_decode16 (0x9e4e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x100)

private theorem agrees_101 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x101 := by
  sail_decode32 (0x13e39b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x101)

private theorem agrees_102 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x102 := by
  sail_decode16 (0x99a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x102)

private theorem agrees_103 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x103 := by
  sail_decode16 (0x99ca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x103)

private theorem agrees_104 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x104 := by
  sail_decode16 (0x9ece#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x104)

private theorem agrees_105 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x105 := by
  sail_decode32 (0x13eb4b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x105)

private theorem agrees_106 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x106 := by
  sail_decode16 (0x9f26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x106)

private theorem agrees_107 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x107 := by
  sail_decode16 (0x829a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x107)

private theorem agrees_108 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x108 := by
  sail_decode16 (0x831e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x108)

private theorem agrees_109 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x109 := by
  sail_decode16 (0x83f2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x109)

private theorem agrees_10a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x10a := by
  sail_decode16 (0x8e76#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x10a)

private theorem agrees_10b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x10b := by
  sail_decode16 (0x8efa#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x10b)

private theorem agrees_10c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x10c := by
  sail_decode32 (0x1863f83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x10c)

private theorem agrees_10d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x10d := by
  sail_decode16 (0x4981#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x10d)

private theorem agrees_10e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x10e := by
  sail_decode32 (0x3f704b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x10e)

private theorem agrees_10f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x10f := by
  sail_decode32 (0x3f73933#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x10f)

private theorem agrees_110 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x110 := by
  sail_decode16 (0x92a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x110)

private theorem agrees_111 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x111 := by
  sail_decode32 (0x92b4b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x111)

private theorem agrees_112 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x112 := by
  sail_decode16 (0x92ce#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x112)

private theorem agrees_113 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x113 := by
  sail_decode32 (0x132b9b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x113)

private theorem agrees_114 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x114 := by
  sail_decode16 (0x99a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x114)

private theorem agrees_115 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x115 := by
  sail_decode16 (0x99ca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x115)

private theorem agrees_116 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x116 := by
  sail_decode32 (0x3f784b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x116)

private theorem agrees_117 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x117 := by
  sail_decode32 (0x3f7b933#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x117)

private theorem agrees_118 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x118 := by
  sail_decode16 (0x9326#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x118)

private theorem agrees_119 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x119 := by
  sail_decode32 (0x9334b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x119)

private theorem agrees_11a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x11a := by
  sail_decode16 (0x934e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x11a)

private theorem agrees_11b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x11b := by
  sail_decode32 (0x13339b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x11b)

private theorem agrees_11c (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x11c := by
  sail_decode16 (0x99a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x11c)

private theorem agrees_11d (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x11d := by
  sail_decode16 (0x99ca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x11d)

private theorem agrees_11e (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x11e := by
  sail_decode32 (0x3f804b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x11e)

private theorem agrees_11f (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x11f := by
  sail_decode32 (0x3f83933#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x11f)

private theorem agrees_120 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x120 := by
  sail_decode16 (0x93a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x120)

private theorem agrees_121 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x121 := by
  sail_decode32 (0x93b4b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x121)

private theorem agrees_122 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x122 := by
  sail_decode16 (0x93ce#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x122)

private theorem agrees_123 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x123 := by
  sail_decode32 (0x133b9b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x123)

private theorem agrees_124 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x124 := by
  sail_decode16 (0x99a6#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x124)

private theorem agrees_125 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x125 := by
  sail_decode16 (0x99ca#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x125)

private theorem agrees_126 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x126 := by
  sail_decode32 (0x3f884b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x126)

private theorem agrees_127 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x127 := by
  sail_decode32 (0x3f8b933#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x127)

private theorem agrees_128 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x128 := by
  sail_decode16 (0x9e26#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x128)

private theorem agrees_129 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x129 := by
  sail_decode32 (0x9e34b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x129)

private theorem agrees_12a (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x12a := by
  sail_decode16 (0x9e4e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x12a)

private theorem agrees_12b (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s 0x12b := by
  sail_decode32 (0x13e39b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions[idx]!) 0x12b)

def ed25519scalarmulDecodeStarts3 : List Nat := [0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xeb, 0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa, 0xfb, 0xfc, 0xfd, 0xfe, 0xff, 0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106, 0x107, 0x108, 0x109, 0x10a, 0x10b, 0x10c, 0x10d, 0x10e, 0x10f, 0x110, 0x111, 0x112, 0x113, 0x114, 0x115, 0x116, 0x117, 0x118, 0x119, 0x11a, 0x11b, 0x11c, 0x11d, 0x11e, 0x11f, 0x120, 0x121, 0x122, 0x123, 0x124, 0x125, 0x126, 0x127, 0x128, 0x129, 0x12a, 0x12b]

theorem ed25519scalarmulDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519scalarmulDecodeStarts3) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_e1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_e2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_e3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_e4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_e5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_e6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_e7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_e8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_e9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_ea s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_eb s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_ec s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_ed s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_ee s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_ef s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_f9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_fa s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_fb s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_fc s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_fd s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_fe s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_ff s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_100 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_101 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_102 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_103 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_104 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_105 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_106 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_107 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_108 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_109 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_10a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_10b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_10c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_10d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_10e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_10f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_110 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_111 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_112 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_113 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_114 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_115 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_116 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_117 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_118 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_119 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_11a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_11b s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_11c s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_11d s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_11e s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_11f s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_120 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_121 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_122 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_123 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_124 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_125 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_126 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_127 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_128 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_129 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_12a s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s) (agrees_12b s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort

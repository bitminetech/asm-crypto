import Proofs.KzgRootsOfUnity.RISCVCode

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 8192
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off member
  rcases List.mem_cons.mp member with rfl | later
  · exact h
  · exact hs off later

private theorem roots_of_unity_agrees_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 0 := by
  sail_decode16 (0x7171#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 0)

private theorem roots_of_unity_agrees_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 1 := by
  sail_decode16 (0xe086#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 1)

private theorem roots_of_unity_agrees_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 2 := by
  sail_decode16 (0xe4a2#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 2)

private theorem roots_of_unity_agrees_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 3 := by
  sail_decode16 (0xe8a6#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 3)

private theorem roots_of_unity_agrees_4 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 4 := by
  sail_decode16 (0xecca#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 4)

private theorem roots_of_unity_agrees_5 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 5 := by
  sail_decode16 (0xf0ce#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 5)

private theorem roots_of_unity_agrees_6 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 6 := by
  sail_decode16 (0xf4d2#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 6)

private theorem roots_of_unity_agrees_7 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 7 := by
  sail_decode16 (0xf8d6#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 7)

private theorem roots_of_unity_agrees_8 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 8 := by
  sail_decode16 (0xfcda#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 8)

private theorem roots_of_unity_agrees_9 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 9 := by
  sail_decode16 (0xe15e#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 9)

private theorem roots_of_unity_agrees_10 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 10 := by
  sail_decode16 (0xe562#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 10)

private theorem roots_of_unity_agrees_11 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 11 := by
  sail_decode16 (0xe966#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 11)

private theorem roots_of_unity_agrees_12 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 12 := by
  sail_decode16 (0xed6a#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 12)

private theorem roots_of_unity_agrees_13 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 13 := by
  sail_decode16 (0xf16e#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 13)

private theorem roots_of_unity_agrees_14 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 14 := by
  sail_decode16 (0x84aa#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 14)

private theorem roots_of_unity_agrees_15 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 15 := by
  sail_decode16 (0x892e#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 15)

private theorem roots_of_unity_agrees_16 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 16 := by
  sail_decode16 (0x4281#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 16)

private theorem roots_of_unity_agrees_17 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 17 := by
  sail_decode16 (0x834a#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 17)

private theorem roots_of_unity_agrees_18 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 18 := by
  sail_decode32 (0x135313#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 18)

private theorem roots_of_unity_agrees_19 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 19 := by
  sail_decode32 (0x30463#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 19)

private theorem roots_of_unity_agrees_20 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 20 := by
  sail_decode16 (0x285#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 20)

private theorem roots_of_unity_agrees_21 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 21 := by
  sail_decode16 (0xbfdd#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 21)

private theorem roots_of_unity_agrees_22 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 22 := by
  sail_decode32 (0x4000313#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 22)

private theorem roots_of_unity_agrees_23 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 23 := by
  sail_decode32 (0x40530333#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 23)

private theorem roots_of_unity_agrees_24 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 24 := by
  sail_decode32 (0x4397#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 24)

private theorem roots_of_unity_agrees_25 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 25 := by
  sail_decode32 (0xdc838393#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 25)

private theorem roots_of_unity_agrees_26 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 26 := by
  sail_decode32 (0x3b603#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 26)

private theorem roots_of_unity_agrees_27 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 27 := by
  sail_decode32 (0x83b683#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 27)

private theorem roots_of_unity_agrees_28 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 28 := by
  sail_decode32 (0x103b703#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 28)

private theorem roots_of_unity_agrees_29 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 29 := by
  sail_decode32 (0x183b783#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 29)

private theorem roots_of_unity_agrees_30 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 30 := by
  sail_decode32 (0x565633#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 30)

private theorem roots_of_unity_agrees_31 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 31 := by
  sail_decode32 (0x669833#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 31)

private theorem roots_of_unity_agrees_32 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 32 := by
  sail_decode32 (0x1066633#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 32)

private theorem roots_of_unity_agrees_33 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 33 := by
  sail_decode32 (0x56d6b3#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 33)

private theorem roots_of_unity_agrees_34 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 34 := by
  sail_decode32 (0x671833#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 34)

private theorem roots_of_unity_agrees_35 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 35 := by
  sail_decode32 (0x106e6b3#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 35)

private theorem roots_of_unity_agrees_36 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 36 := by
  sail_decode32 (0x575733#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 36)

private theorem roots_of_unity_agrees_37 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 37 := by
  sail_decode32 (0x679833#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 37)

private theorem roots_of_unity_agrees_38 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 38 := by
  sail_decode32 (0x1076733#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 38)

private theorem roots_of_unity_agrees_39 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 39 := by
  sail_decode32 (0x57d7b3#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 39)

private theorem roots_of_unity_agrees_40 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 40 := by
  sail_decode16 (0xe032#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 40)

private theorem roots_of_unity_agrees_41 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 41 := by
  sail_decode16 (0xe436#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 41)

private theorem roots_of_unity_agrees_42 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 42 := by
  sail_decode16 (0xe83a#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 42)

private theorem roots_of_unity_agrees_43 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 43 := by
  sail_decode16 (0xec3e#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 43)

private theorem roots_of_unity_agrees_44 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 44 := by
  sail_decode16 (0x1008#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 44)

private theorem roots_of_unity_agrees_45 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 45 := by
  sail_decode16 (0x459d#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 45)

private theorem roots_of_unity_agrees_46 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 46 := by
  sail_decode32 (0xd7dff0ef#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 46)

private theorem roots_of_unity_agrees_47 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 47 := by
  sail_decode16 (0x1008#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 47)

private theorem roots_of_unity_agrees_48 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 48 := by
  sail_decode16 (0x100c#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 48)

private theorem roots_of_unity_agrees_49 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 49 := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 49)

private theorem roots_of_unity_agrees_50 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 50 := by
  sail_decode32 (0x8b3ff0ef#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 50)

private theorem roots_of_unity_agrees_51 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 51 := by
  sail_decode32 (0x4e97#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 51)

private theorem roots_of_unity_agrees_52 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 52 := by
  sail_decode32 (0xce6e8e93#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 52)

private theorem roots_of_unity_agrees_53 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 53 := by
  sail_decode32 (0x28e8e93#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 53)

private theorem roots_of_unity_agrees_54 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 54 := by
  sail_decode16 (0x8f26#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 54)

private theorem roots_of_unity_agrees_55 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 55 := by
  sail_decode16 (0x4391#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 55)

private theorem roots_of_unity_agrees_56 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 56 := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 56)

private theorem roots_of_unity_agrees_57 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 57 := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 57)

private theorem roots_of_unity_agrees_58 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 58 := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 58)

private theorem roots_of_unity_agrees_59 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 59 := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 59)

private theorem roots_of_unity_agrees_60 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 60 := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 60)

private theorem roots_of_unity_agrees_61 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 61 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 61)

private theorem roots_of_unity_agrees_62 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 62 := by
  sail_decode16 (0x4985#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 62)

private theorem roots_of_unity_agrees_63 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 63 := by
  sail_decode32 (0x129fc63#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 63)

private theorem roots_of_unity_agrees_64 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 64 := by
  sail_decode32 (0x599513#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 64)

private theorem roots_of_unity_agrees_65 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 65 := by
  sail_decode16 (0x9526#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 65)

private theorem roots_of_unity_agrees_66 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 66 := by
  sail_decode32 (0xfe050593#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 66)

private theorem roots_of_unity_agrees_67 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 67 := by
  sail_decode16 (0x1010#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 67)

private theorem roots_of_unity_agrees_68 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 68 := by
  sail_decode32 (0x8caff0ef#32) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 68)

private theorem roots_of_unity_agrees_69 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 69 := by
  sail_decode16 (0x985#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 69)

private theorem roots_of_unity_agrees_70 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 70 := by
  sail_decode16 (0xb7ed#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 70)

private theorem roots_of_unity_agrees_71 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 71 := by
  sail_decode16 (0x6086#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 71)

private theorem roots_of_unity_agrees_72 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 72 := by
  sail_decode16 (0x6426#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 72)

private theorem roots_of_unity_agrees_73 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 73 := by
  sail_decode16 (0x64c6#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 73)

private theorem roots_of_unity_agrees_74 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 74 := by
  sail_decode16 (0x6966#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 74)

private theorem roots_of_unity_agrees_75 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 75 := by
  sail_decode16 (0x7986#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 75)

private theorem roots_of_unity_agrees_76 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 76 := by
  sail_decode16 (0x7a26#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 76)

private theorem roots_of_unity_agrees_77 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 77 := by
  sail_decode16 (0x7ac6#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 77)

private theorem roots_of_unity_agrees_78 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 78 := by
  sail_decode16 (0x7b66#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 78)

private theorem roots_of_unity_agrees_79 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 79 := by
  sail_decode16 (0x6b8a#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 79)

private theorem roots_of_unity_agrees_80 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 80 := by
  sail_decode16 (0x6c2a#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 80)

private theorem roots_of_unity_agrees_81 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 81 := by
  sail_decode16 (0x6cca#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 81)

private theorem roots_of_unity_agrees_82 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 82 := by
  sail_decode16 (0x6d6a#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 82)

private theorem roots_of_unity_agrees_83 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 83 := by
  sail_decode16 (0x7d8a#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 83)

private theorem roots_of_unity_agrees_84 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 84 := by
  sail_decode16 (0x614d#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 84)

private theorem roots_of_unity_agrees_85 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s 85 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.Kzg.RootsOfUnity.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions[i]!) 85)

def kzgRootsOfUnityStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem kzgRootsOfUnityDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgRootsOfUnityStarts0) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_15 s profile) (
   (by simp)))))))))))))))))) off h

def kzgRootsOfUnityStarts1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem kzgRootsOfUnityDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgRootsOfUnityStarts1) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_17 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_31 s profile) (
   (by simp)))))))))))))))))) off h

def kzgRootsOfUnityStarts2 : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem kzgRootsOfUnityDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgRootsOfUnityStarts2) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_35 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_36 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_37 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_38 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_39 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_40 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_41 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_42 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_43 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_44 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_45 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_46 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_47 s profile) (
   (by simp)))))))))))))))))) off h

def kzgRootsOfUnityStarts3 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

theorem kzgRootsOfUnityDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgRootsOfUnityStarts3) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_48 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_49 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_50 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_51 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_52 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_53 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_54 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_55 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_56 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_57 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_58 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_59 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_60 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_61 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_62 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_63 s profile) (
   (by simp)))))))))))))))))) off h

def kzgRootsOfUnityStarts4 : List Nat := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]

theorem kzgRootsOfUnityDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgRootsOfUnityStarts4) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_64 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_65 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_66 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_67 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_68 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_69 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_70 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_71 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_72 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_73 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_74 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_75 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_76 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_77 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_78 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_79 s profile) (
   (by simp)))))))))))))))))) off h

def kzgRootsOfUnityStarts5 : List Nat := [80, 81, 82, 83, 84, 85]

theorem kzgRootsOfUnityDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgRootsOfUnityStarts5) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_80 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_81 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_82 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_83 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_84 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s) (roots_of_unity_agrees_85 s profile) (
   (by simp)))))))) off h

def kzgRootsOfUnityStarts : List Nat := kzgRootsOfUnityStarts0 ++ kzgRootsOfUnityStarts1 ++ kzgRootsOfUnityStarts2 ++ kzgRootsOfUnityStarts3 ++ kzgRootsOfUnityStarts4 ++ kzgRootsOfUnityStarts5

theorem kzgRootsOfUnityDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgRootsOfUnityStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.RISCV64.projection Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.riscvInstructions) s off := by
  unfold kzgRootsOfUnityStarts at h
  simp only [List.mem_append] at h
  rcases h with (((((h0 | h1) | h2) | h3) | h4) | h5)
  · exact kzgRootsOfUnityDecodePart0 s profile off h0
  · exact kzgRootsOfUnityDecodePart1 s profile off h1
  · exact kzgRootsOfUnityDecodePart2 s profile off h2
  · exact kzgRootsOfUnityDecodePart3 s profile off h3
  · exact kzgRootsOfUnityDecodePart4 s profile off h4
  · exact kzgRootsOfUnityDecodePart5 s profile off h5

end Crypto.RISCV64.SailPort

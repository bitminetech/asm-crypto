import Models.KzgFrFromDigestImage
import Models.RISCV64SailDecodePoly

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

private theorem fr_from_digest_agrees_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 0 := by
  sail_decode16 (0x7175#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 0)

private theorem fr_from_digest_agrees_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 1 := by
  sail_decode16 (0xf006#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 1)

private theorem fr_from_digest_agrees_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 2 := by
  sail_decode16 (0xf422#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 2)

private theorem fr_from_digest_agrees_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 3 := by
  sail_decode16 (0xf826#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 3)

private theorem fr_from_digest_agrees_4 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 4 := by
  sail_decode16 (0xfc4a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 4)

private theorem fr_from_digest_agrees_5 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 5 := by
  sail_decode16 (0xe0ce#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 5)

private theorem fr_from_digest_agrees_6 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 6 := by
  sail_decode16 (0xe4d2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 6)

private theorem fr_from_digest_agrees_7 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 7 := by
  sail_decode16 (0xe8d6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 7)

private theorem fr_from_digest_agrees_8 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 8 := by
  sail_decode16 (0xecda#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 8)

private theorem fr_from_digest_agrees_9 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 9 := by
  sail_decode16 (0xf0de#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 9)

private theorem fr_from_digest_agrees_10 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 10 := by
  sail_decode16 (0xf4e2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 10)

private theorem fr_from_digest_agrees_11 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 11 := by
  sail_decode16 (0xf8e6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 11)

private theorem fr_from_digest_agrees_12 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 12 := by
  sail_decode16 (0xfcea#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 12)

private theorem fr_from_digest_agrees_13 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 13 := by
  sail_decode16 (0xe16e#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 13)

private theorem fr_from_digest_agrees_14 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 14 := by
  sail_decode32 (0x185c603#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 14)

private theorem fr_from_digest_agrees_15 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 15 := by
  sail_decode16 (0x622#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 15)

private theorem fr_from_digest_agrees_16 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 16 := by
  sail_decode32 (0x195cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 16)

private theorem fr_from_digest_agrees_17 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 17 := by
  sail_decode32 (0x1f66633#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 17)

private theorem fr_from_digest_agrees_18 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 18 := by
  sail_decode16 (0x622#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 18)

private theorem fr_from_digest_agrees_19 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 19 := by
  sail_decode32 (0x1a5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 19)

private theorem fr_from_digest_agrees_20 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 20 := by
  sail_decode32 (0x1f66633#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 20)

private theorem fr_from_digest_agrees_21 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 21 := by
  sail_decode16 (0x622#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 21)

private theorem fr_from_digest_agrees_22 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 22 := by
  sail_decode32 (0x1b5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 22)

private theorem fr_from_digest_agrees_23 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 23 := by
  sail_decode32 (0x1f66633#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 23)

private theorem fr_from_digest_agrees_24 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 24 := by
  sail_decode16 (0x622#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 24)

private theorem fr_from_digest_agrees_25 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 25 := by
  sail_decode32 (0x1c5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 25)

private theorem fr_from_digest_agrees_26 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 26 := by
  sail_decode32 (0x1f66633#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 26)

private theorem fr_from_digest_agrees_27 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 27 := by
  sail_decode16 (0x622#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 27)

private theorem fr_from_digest_agrees_28 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 28 := by
  sail_decode32 (0x1d5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 28)

private theorem fr_from_digest_agrees_29 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 29 := by
  sail_decode32 (0x1f66633#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 29)

private theorem fr_from_digest_agrees_30 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 30 := by
  sail_decode16 (0x622#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 30)

private theorem fr_from_digest_agrees_31 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 31 := by
  sail_decode32 (0x1e5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 31)

private theorem fr_from_digest_agrees_32 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 32 := by
  sail_decode32 (0x1f66633#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 32)

private theorem fr_from_digest_agrees_33 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 33 := by
  sail_decode16 (0x622#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 33)

private theorem fr_from_digest_agrees_34 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 34 := by
  sail_decode32 (0x1f5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 34)

private theorem fr_from_digest_agrees_35 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 35 := by
  sail_decode32 (0x1f66633#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 35)

private theorem fr_from_digest_agrees_36 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 36 := by
  sail_decode32 (0x105c683#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 36)

private theorem fr_from_digest_agrees_37 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 37 := by
  sail_decode16 (0x6a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 37)

private theorem fr_from_digest_agrees_38 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 38 := by
  sail_decode32 (0x115cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 38)

private theorem fr_from_digest_agrees_39 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 39 := by
  sail_decode32 (0x1f6e6b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 39)

private theorem fr_from_digest_agrees_40 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 40 := by
  sail_decode16 (0x6a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 40)

private theorem fr_from_digest_agrees_41 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 41 := by
  sail_decode32 (0x125cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 41)

private theorem fr_from_digest_agrees_42 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 42 := by
  sail_decode32 (0x1f6e6b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 42)

private theorem fr_from_digest_agrees_43 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 43 := by
  sail_decode16 (0x6a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 43)

private theorem fr_from_digest_agrees_44 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 44 := by
  sail_decode32 (0x135cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 44)

private theorem fr_from_digest_agrees_45 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 45 := by
  sail_decode32 (0x1f6e6b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 45)

private theorem fr_from_digest_agrees_46 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 46 := by
  sail_decode16 (0x6a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 46)

private theorem fr_from_digest_agrees_47 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 47 := by
  sail_decode32 (0x145cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 47)

private theorem fr_from_digest_agrees_48 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 48 := by
  sail_decode32 (0x1f6e6b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 48)

private theorem fr_from_digest_agrees_49 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 49 := by
  sail_decode16 (0x6a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 49)

private theorem fr_from_digest_agrees_50 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 50 := by
  sail_decode32 (0x155cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 50)

private theorem fr_from_digest_agrees_51 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 51 := by
  sail_decode32 (0x1f6e6b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 51)

private theorem fr_from_digest_agrees_52 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 52 := by
  sail_decode16 (0x6a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 52)

private theorem fr_from_digest_agrees_53 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 53 := by
  sail_decode32 (0x165cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 53)

private theorem fr_from_digest_agrees_54 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 54 := by
  sail_decode32 (0x1f6e6b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 54)

private theorem fr_from_digest_agrees_55 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 55 := by
  sail_decode16 (0x6a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 55)

private theorem fr_from_digest_agrees_56 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 56 := by
  sail_decode32 (0x175cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 56)

private theorem fr_from_digest_agrees_57 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 57 := by
  sail_decode32 (0x1f6e6b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 57)

private theorem fr_from_digest_agrees_58 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 58 := by
  sail_decode32 (0x85c703#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 58)

private theorem fr_from_digest_agrees_59 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 59 := by
  sail_decode16 (0x722#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 59)

private theorem fr_from_digest_agrees_60 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 60 := by
  sail_decode32 (0x95cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 60)

private theorem fr_from_digest_agrees_61 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 61 := by
  sail_decode32 (0x1f76733#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 61)

private theorem fr_from_digest_agrees_62 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 62 := by
  sail_decode16 (0x722#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 62)

private theorem fr_from_digest_agrees_63 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 63 := by
  sail_decode32 (0xa5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 63)

private theorem fr_from_digest_agrees_64 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 64 := by
  sail_decode32 (0x1f76733#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 64)

private theorem fr_from_digest_agrees_65 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 65 := by
  sail_decode16 (0x722#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 65)

private theorem fr_from_digest_agrees_66 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 66 := by
  sail_decode32 (0xb5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 66)

private theorem fr_from_digest_agrees_67 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 67 := by
  sail_decode32 (0x1f76733#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 67)

private theorem fr_from_digest_agrees_68 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 68 := by
  sail_decode16 (0x722#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 68)

private theorem fr_from_digest_agrees_69 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 69 := by
  sail_decode32 (0xc5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 69)

private theorem fr_from_digest_agrees_70 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 70 := by
  sail_decode32 (0x1f76733#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 70)

private theorem fr_from_digest_agrees_71 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 71 := by
  sail_decode16 (0x722#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 71)

private theorem fr_from_digest_agrees_72 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 72 := by
  sail_decode32 (0xd5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 72)

private theorem fr_from_digest_agrees_73 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 73 := by
  sail_decode32 (0x1f76733#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 73)

private theorem fr_from_digest_agrees_74 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 74 := by
  sail_decode16 (0x722#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 74)

private theorem fr_from_digest_agrees_75 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 75 := by
  sail_decode32 (0xe5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 75)

private theorem fr_from_digest_agrees_76 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 76 := by
  sail_decode32 (0x1f76733#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 76)

private theorem fr_from_digest_agrees_77 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 77 := by
  sail_decode16 (0x722#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 77)

private theorem fr_from_digest_agrees_78 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 78 := by
  sail_decode32 (0xf5cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 78)

private theorem fr_from_digest_agrees_79 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 79 := by
  sail_decode32 (0x1f76733#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 79)

private theorem fr_from_digest_agrees_80 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 80 := by
  sail_decode32 (0x5c783#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 80)

private theorem fr_from_digest_agrees_81 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 81 := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 81)

private theorem fr_from_digest_agrees_82 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 82 := by
  sail_decode32 (0x15cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 82)

private theorem fr_from_digest_agrees_83 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 83 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 83)

private theorem fr_from_digest_agrees_84 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 84 := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 84)

private theorem fr_from_digest_agrees_85 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 85 := by
  sail_decode32 (0x25cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 85)

private theorem fr_from_digest_agrees_86 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 86 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 86)

private theorem fr_from_digest_agrees_87 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 87 := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 87)

private theorem fr_from_digest_agrees_88 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 88 := by
  sail_decode32 (0x35cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 88)

private theorem fr_from_digest_agrees_89 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 89 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 89)

private theorem fr_from_digest_agrees_90 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 90 := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 90)

private theorem fr_from_digest_agrees_91 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 91 := by
  sail_decode32 (0x45cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 91)

private theorem fr_from_digest_agrees_92 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 92 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 92)

private theorem fr_from_digest_agrees_93 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 93 := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 93)

private theorem fr_from_digest_agrees_94 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 94 := by
  sail_decode32 (0x55cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 94)

private theorem fr_from_digest_agrees_95 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 95 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 95)

private theorem fr_from_digest_agrees_96 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 96 := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 96)

private theorem fr_from_digest_agrees_97 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 97 := by
  sail_decode32 (0x65cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 97)

private theorem fr_from_digest_agrees_98 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 98 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 98)

private theorem fr_from_digest_agrees_99 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 99 := by
  sail_decode16 (0x7a2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 99)

private theorem fr_from_digest_agrees_100 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 100 := by
  sail_decode32 (0x75cf83#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 100)

private theorem fr_from_digest_agrees_101 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 101 := by
  sail_decode32 (0x1f7e7b3#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 101)

private theorem fr_from_digest_agrees_102 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 102 := by
  sail_decode16 (0xe032#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 102)

private theorem fr_from_digest_agrees_103 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 103 := by
  sail_decode16 (0xe436#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 103)

private theorem fr_from_digest_agrees_104 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 104 := by
  sail_decode16 (0xe83a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 104)

private theorem fr_from_digest_agrees_105 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 105 := by
  sail_decode16 (0xec3e#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 105)

private theorem fr_from_digest_agrees_106 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 106 := by
  sail_decode16 (0x858a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 106)

private theorem fr_from_digest_agrees_107 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 107 := by
  sail_decode32 (0x4617#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 107)

private theorem fr_from_digest_agrees_108 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 108 := by
  sail_decode32 (0xfaa60613#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 108)

private theorem fr_from_digest_agrees_109 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 109 := by
  sail_decode32 (0x4860613#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 109)

private theorem fr_from_digest_agrees_110 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 110 := by
  sail_decode32 (0xbb6ff0ef#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 110)

private theorem fr_from_digest_agrees_111 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 111 := by
  sail_decode16 (0x7082#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 111)

private theorem fr_from_digest_agrees_112 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 112 := by
  sail_decode16 (0x7422#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 112)

private theorem fr_from_digest_agrees_113 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 113 := by
  sail_decode16 (0x74c2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 113)

private theorem fr_from_digest_agrees_114 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 114 := by
  sail_decode16 (0x7962#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 114)

private theorem fr_from_digest_agrees_115 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 115 := by
  sail_decode16 (0x6986#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 115)

private theorem fr_from_digest_agrees_116 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 116 := by
  sail_decode16 (0x6a26#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 116)

private theorem fr_from_digest_agrees_117 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 117 := by
  sail_decode16 (0x6ac6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 117)

private theorem fr_from_digest_agrees_118 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 118 := by
  sail_decode16 (0x6b66#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 118)

private theorem fr_from_digest_agrees_119 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 119 := by
  sail_decode16 (0x7b86#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 119)

private theorem fr_from_digest_agrees_120 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 120 := by
  sail_decode16 (0x7c26#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 120)

private theorem fr_from_digest_agrees_121 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 121 := by
  sail_decode16 (0x7cc6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 121)

private theorem fr_from_digest_agrees_122 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 122 := by
  sail_decode16 (0x7d66#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 122)

private theorem fr_from_digest_agrees_123 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 123 := by
  sail_decode16 (0x6d8a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 123)

private theorem fr_from_digest_agrees_124 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 124 := by
  sail_decode16 (0x6149#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 124)

private theorem fr_from_digest_agrees_125 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s 125 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions[i]!) 125)

def kzgFrFromDigestStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem kzgFrFromDigestDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromDigestStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_15 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrFromDigestStarts1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem kzgFrFromDigestDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromDigestStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_17 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_31 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrFromDigestStarts2 : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem kzgFrFromDigestDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromDigestStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_35 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_36 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_37 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_38 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_39 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_40 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_41 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_42 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_43 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_44 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_45 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_46 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_47 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrFromDigestStarts3 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

theorem kzgFrFromDigestDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromDigestStarts3) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_48 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_49 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_50 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_51 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_52 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_53 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_54 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_55 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_56 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_57 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_58 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_59 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_60 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_61 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_62 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_63 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrFromDigestStarts4 : List Nat := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]

theorem kzgFrFromDigestDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromDigestStarts4) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_64 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_65 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_66 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_67 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_68 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_69 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_70 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_71 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_72 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_73 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_74 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_75 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_76 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_77 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_78 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_79 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrFromDigestStarts5 : List Nat := [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

theorem kzgFrFromDigestDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromDigestStarts5) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_80 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_81 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_82 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_83 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_84 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_85 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_86 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_87 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_88 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_89 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_90 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_91 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_92 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_93 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_94 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_95 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrFromDigestStarts6 : List Nat := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]

theorem kzgFrFromDigestDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromDigestStarts6) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_96 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_97 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_98 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_99 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_100 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_101 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_102 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_103 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_104 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_105 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_106 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_107 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_108 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_109 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_110 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_111 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrFromDigestStarts7 : List Nat := [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125]

theorem kzgFrFromDigestDecodePart7 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromDigestStarts7) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_112 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_113 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_114 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_115 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_116 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_117 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_118 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_119 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_120 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_121 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_122 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_123 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_124 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s) (fr_from_digest_agrees_125 s profile) (
   (by simp)))))))))))))))) off h

def kzgFrFromDigestStarts : List Nat := kzgFrFromDigestStarts0 ++ kzgFrFromDigestStarts1 ++ kzgFrFromDigestStarts2 ++ kzgFrFromDigestStarts3 ++ kzgFrFromDigestStarts4 ++ kzgFrFromDigestStarts5 ++ kzgFrFromDigestStarts6 ++ kzgFrFromDigestStarts7

theorem kzgFrFromDigestDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromDigestStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off := by
  unfold kzgFrFromDigestStarts at h
  simp only [List.mem_append] at h
  rcases h with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)
  · exact kzgFrFromDigestDecodePart0 s profile off h0
  · exact kzgFrFromDigestDecodePart1 s profile off h1
  · exact kzgFrFromDigestDecodePart2 s profile off h2
  · exact kzgFrFromDigestDecodePart3 s profile off h3
  · exact kzgFrFromDigestDecodePart4 s profile off h4
  · exact kzgFrFromDigestDecodePart5 s profile off h5
  · exact kzgFrFromDigestDecodePart6 s profile off h6
  · exact kzgFrFromDigestDecodePart7 s profile off h7

end Crypto.RISCV64.SailPort

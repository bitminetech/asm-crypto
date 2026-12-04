import Models.Ed25519FreezeImage
import Models.RISCV64SailDecodePoly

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

private theorem freeze_agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 0 := by
  sail_decode16 (0x6194#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 0)

private theorem freeze_agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 1 := by
  sail_decode16 (0x6598#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 1)

private theorem freeze_agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 2 := by
  sail_decode16 (0x699c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 2)

private theorem freeze_agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 3 := by
  sail_decode32 (0x185b803#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 3)

private theorem freeze_agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 4 := by
  sail_decode32 (0x3f85293#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 4)

private theorem freeze_agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 5 := by
  sail_decode16 (0x806#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 5)

private theorem freeze_agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 6 := by
  sail_decode32 (0x185813#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 6)

private theorem freeze_agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 7 := by
  sail_decode16 (0x434d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 7)

private theorem freeze_agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 8 := by
  sail_decode32 (0x26282b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 8)

private theorem freeze_agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 9 := by
  sail_decode16 (0x9696#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 9)

private theorem freeze_agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 10 := by
  sail_decode32 (0x56b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 10)

private theorem freeze_agrees_11 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 11 := by
  sail_decode16 (0x9716#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 11)

private theorem freeze_agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 12 := by
  sail_decode32 (0x5732b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 12)

private theorem freeze_agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 13 := by
  sail_decode16 (0x9796#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 13)

private theorem freeze_agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 14 := by
  sail_decode32 (0x57b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 14)

private theorem freeze_agrees_15 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 15 := by
  sail_decode16 (0x9816#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 15)

private theorem freeze_agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 16 := by
  sail_decode32 (0x3f85293#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 16)

private theorem freeze_agrees_17 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 17 := by
  sail_decode16 (0x806#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 17)

private theorem freeze_agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 18 := by
  sail_decode32 (0x185813#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 18)

private theorem freeze_agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 19 := by
  sail_decode16 (0x434d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 19)

private theorem freeze_agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 20 := by
  sail_decode32 (0x26282b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 20)

private theorem freeze_agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 21 := by
  sail_decode16 (0x9696#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 21)

private theorem freeze_agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 22 := by
  sail_decode32 (0x56b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 22)

private theorem freeze_agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 23 := by
  sail_decode16 (0x9716#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 23)

private theorem freeze_agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 24 := by
  sail_decode32 (0x5732b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 24)

private theorem freeze_agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 25 := by
  sail_decode16 (0x9796#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 25)

private theorem freeze_agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 26 := by
  sail_decode32 (0x57b2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 26)

private theorem freeze_agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 27 := by
  sail_decode16 (0x9816#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 27)

private theorem freeze_agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 28 := by
  sail_decode32 (0x1368e13#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 28)

private theorem freeze_agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 29 := by
  sail_decode32 (0xde32b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 29)

private theorem freeze_agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 30 := by
  sail_decode32 (0x570eb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 30)

private theorem freeze_agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 31 := by
  sail_decode32 (0x5eb2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 31)

private theorem freeze_agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 32 := by
  sail_decode32 (0x578f33#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 32)

private theorem freeze_agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 33 := by
  sail_decode32 (0x5f32b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 33)

private theorem freeze_agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 34 := by
  sail_decode32 (0x580fb3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 34)

private theorem freeze_agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 35 := by
  sail_decode32 (0x3ffd313#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 35)

private theorem freeze_agrees_36 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 36 := by
  sail_decode32 (0x40600333#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 36)

private theorem freeze_agrees_37 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 37 := by
  sail_decode16 (0xf86#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 37)

private theorem freeze_agrees_38 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 38 := by
  sail_decode32 (0x1fdf93#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 38)

private theorem freeze_agrees_39 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 39 := by
  sail_decode32 (0x1c6c2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 39)

private theorem freeze_agrees_40 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 40 := by
  sail_decode32 (0x62f2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 40)

private theorem freeze_agrees_41 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 41 := by
  sail_decode32 (0x56c6b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 41)

private theorem freeze_agrees_42 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 42 := by
  sail_decode32 (0x1d742b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 42)

private theorem freeze_agrees_43 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 43 := by
  sail_decode32 (0x62f2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 43)

private theorem freeze_agrees_44 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 44 := by
  sail_decode32 (0x574733#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 44)

private theorem freeze_agrees_45 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 45 := by
  sail_decode32 (0x1e7c2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 45)

private theorem freeze_agrees_46 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 46 := by
  sail_decode32 (0x62f2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 46)

private theorem freeze_agrees_47 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 47 := by
  sail_decode32 (0x57c7b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 47)

private theorem freeze_agrees_48 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 48 := by
  sail_decode32 (0x1f842b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 48)

private theorem freeze_agrees_49 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 49 := by
  sail_decode32 (0x62f2b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 49)

private theorem freeze_agrees_50 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 50 := by
  sail_decode32 (0x584833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 50)

private theorem freeze_agrees_51 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 51 := by
  sail_decode16 (0xe114#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 51)

private theorem freeze_agrees_52 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 52 := by
  sail_decode16 (0xe518#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 52)

private theorem freeze_agrees_53 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 53 := by
  sail_decode16 (0xe91c#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 53)

private theorem freeze_agrees_54 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 54 := by
  sail_decode32 (0x1053c23#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 54)

private theorem freeze_agrees_55 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s 55 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions[idx]!) 55)

def ed25519FreezeStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem ed25519FreezeDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519FreezeStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_15 s profile) (
   (by simp)))))))))))))))))) off h

def ed25519FreezeStarts1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem ed25519FreezeDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519FreezeStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_17 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_31 s profile) (
   (by simp)))))))))))))))))) off h

def ed25519FreezeStarts2 : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem ed25519FreezeDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519FreezeStarts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_35 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_36 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_37 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_38 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_39 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_40 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_41 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_42 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_43 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_44 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_45 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_46 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_47 s profile) (
   (by simp)))))))))))))))))) off h

def ed25519FreezeStarts3 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55]

theorem ed25519FreezeDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519FreezeStarts3) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_48 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_49 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_50 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_51 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_52 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_53 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_54 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s) (freeze_agrees_55 s profile) (
   (by simp)))))))))) off h

def ed25519FreezeStarts : List Nat := ed25519FreezeStarts0 ++ ed25519FreezeStarts1 ++ ed25519FreezeStarts2 ++ ed25519FreezeStarts3

theorem ed25519FreezeDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ ed25519FreezeStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Freeze.riscvInstructions) s off := by
  unfold ed25519FreezeStarts at h
  rcases List.mem_append.mp h with h012 | h3
  · rcases List.mem_append.mp h012 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · exact ed25519FreezeDecodePart0 s profile off h0
      · exact ed25519FreezeDecodePart1 s profile off h1
    · exact ed25519FreezeDecodePart2 s profile off h2
  · exact ed25519FreezeDecodePart3 s profile off h3

end Crypto.RISCV64.SailPort

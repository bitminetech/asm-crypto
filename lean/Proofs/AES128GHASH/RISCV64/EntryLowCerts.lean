import Proofs.AES128GHASH.RISCV64.NativeSite

namespace AES128GHASH.RV64

open Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

-- Linked offset 0x6
private theorem entryLow_accepts_3 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 3 := by
  sail_decode32 (0x54703#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 3)

-- Linked offset 0xa
private theorem entryLow_accepts_4 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 4 := by
  sail_decode16 (0x722#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 4)

-- Linked offset 0xc
private theorem entryLow_accepts_5 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 5 := by
  sail_decode32 (0x154f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 5)

-- Linked offset 0x10
private theorem entryLow_accepts_6 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 6 := by
  sail_decode32 (0x1f76733#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 6)

-- Linked offset 0x14
private theorem entryLow_accepts_7 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 7 := by
  sail_decode16 (0x722#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 7)

-- Linked offset 0x16
private theorem entryLow_accepts_8 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 8 := by
  sail_decode32 (0x254f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 8)

-- Linked offset 0x1a
private theorem entryLow_accepts_9 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 9 := by
  sail_decode32 (0x1f76733#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 9)

-- Linked offset 0x1e
private theorem entryLow_accepts_10 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 10 := by
  sail_decode16 (0x722#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 10)

-- Linked offset 0x20
private theorem entryLow_accepts_11 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 11 := by
  sail_decode32 (0x354f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 11)

-- Linked offset 0x24
private theorem entryLow_accepts_12 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 12 := by
  sail_decode32 (0x1f76733#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 12)

-- Linked offset 0x28
private theorem entryLow_accepts_13 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 13 := by
  sail_decode16 (0x722#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 13)

-- Linked offset 0x2a
private theorem entryLow_accepts_14 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 14 := by
  sail_decode32 (0x454f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 14)

-- Linked offset 0x2e
private theorem entryLow_accepts_15 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 15 := by
  sail_decode32 (0x1f76733#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 15)

-- Linked offset 0x32
private theorem entryLow_accepts_16 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 16 := by
  sail_decode16 (0x722#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 16)

-- Linked offset 0x34
private theorem entryLow_accepts_17 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 17 := by
  sail_decode32 (0x554f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 17)

-- Linked offset 0x38
private theorem entryLow_accepts_18 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 18 := by
  sail_decode32 (0x1f76733#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 18)

-- Linked offset 0x3c
private theorem entryLow_accepts_19 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 19 := by
  sail_decode16 (0x722#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 19)

-- Linked offset 0x3e
private theorem entryLow_accepts_20 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 20 := by
  sail_decode32 (0x654f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 20)

-- Linked offset 0x42
private theorem entryLow_accepts_21 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 21 := by
  sail_decode32 (0x1f76733#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 21)

-- Linked offset 0x46
private theorem entryLow_accepts_22 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 22 := by
  sail_decode16 (0x722#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 22)

-- Linked offset 0x48
private theorem entryLow_accepts_23 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 23 := by
  sail_decode32 (0x754f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 23)

-- Linked offset 0x4c
private theorem entryLow_accepts_24 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 24 := by
  sail_decode32 (0x1f76733#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 24)

-- Linked offset 0x50
private theorem entryLow_accepts_25 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 25 := by
  sail_decode32 (0x854783#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 25)

-- Linked offset 0x54
private theorem entryLow_accepts_26 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 26 := by
  sail_decode16 (0x7a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 26)

-- Linked offset 0x56
private theorem entryLow_accepts_27 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 27 := by
  sail_decode32 (0x954f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 27)

-- Linked offset 0x5a
private theorem entryLow_accepts_28 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 28 := by
  sail_decode32 (0x1f7e7b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 28)

-- Linked offset 0x5e
private theorem entryLow_accepts_29 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 29 := by
  sail_decode16 (0x7a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 29)

-- Linked offset 0x60
private theorem entryLow_accepts_30 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 30 := by
  sail_decode32 (0xa54f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 30)

-- Linked offset 0x64
private theorem entryLow_accepts_31 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 31 := by
  sail_decode32 (0x1f7e7b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 31)

-- Linked offset 0x68
private theorem entryLow_accepts_32 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 32 := by
  sail_decode16 (0x7a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 32)

-- Linked offset 0x6a
private theorem entryLow_accepts_33 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 33 := by
  sail_decode32 (0xb54f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 33)

-- Linked offset 0x6e
private theorem entryLow_accepts_34 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 34 := by
  sail_decode32 (0x1f7e7b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 34)

-- Linked offset 0x72
private theorem entryLow_accepts_35 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 35 := by
  sail_decode16 (0x7a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 35)

-- Linked offset 0x74
private theorem entryLow_accepts_36 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 36 := by
  sail_decode32 (0xc54f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 36)

-- Linked offset 0x78
private theorem entryLow_accepts_37 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 37 := by
  sail_decode32 (0x1f7e7b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 37)

-- Linked offset 0x7c
private theorem entryLow_accepts_38 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 38 := by
  sail_decode16 (0x7a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 38)

-- Linked offset 0x7e
private theorem entryLow_accepts_39 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 39 := by
  sail_decode32 (0xd54f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 39)

-- Linked offset 0x82
private theorem entryLow_accepts_40 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 40 := by
  sail_decode32 (0x1f7e7b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 40)

-- Linked offset 0x86
private theorem entryLow_accepts_41 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 41 := by
  sail_decode16 (0x7a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 41)

-- Linked offset 0x88
private theorem entryLow_accepts_42 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 42 := by
  sail_decode32 (0xe54f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 42)

-- Linked offset 0x8c
private theorem entryLow_accepts_43 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 43 := by
  sail_decode32 (0x1f7e7b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 43)

-- Linked offset 0x90
private theorem entryLow_accepts_44 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 44 := by
  sail_decode16 (0x7a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 44)

-- Linked offset 0x92
private theorem entryLow_accepts_45 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 45 := by
  sail_decode32 (0xf54f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 45)

-- Linked offset 0x96
private theorem entryLow_accepts_46 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 46 := by
  sail_decode32 (0x1f7e7b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 46)

def entryLowChunkIndexes : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]

theorem entryLow_decode_at (m : RegisterMachine) (profile : DecodeProfile m) (i : Nat)
    (member : i ∈ entryLowChunkIndexes) : DecodeAtIndex m i := by
  simp only [entryLowChunkIndexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact entryLow_accepts_3 m profile
  · exact entryLow_accepts_4 m profile
  · exact entryLow_accepts_5 m profile
  · exact entryLow_accepts_6 m profile
  · exact entryLow_accepts_7 m profile
  · exact entryLow_accepts_8 m profile
  · exact entryLow_accepts_9 m profile
  · exact entryLow_accepts_10 m profile
  · exact entryLow_accepts_11 m profile
  · exact entryLow_accepts_12 m profile
  · exact entryLow_accepts_13 m profile
  · exact entryLow_accepts_14 m profile
  · exact entryLow_accepts_15 m profile
  · exact entryLow_accepts_16 m profile
  · exact entryLow_accepts_17 m profile
  · exact entryLow_accepts_18 m profile
  · exact entryLow_accepts_19 m profile
  · exact entryLow_accepts_20 m profile
  · exact entryLow_accepts_21 m profile
  · exact entryLow_accepts_22 m profile
  · exact entryLow_accepts_23 m profile
  · exact entryLow_accepts_24 m profile
  · exact entryLow_accepts_25 m profile
  · exact entryLow_accepts_26 m profile
  · exact entryLow_accepts_27 m profile
  · exact entryLow_accepts_28 m profile
  · exact entryLow_accepts_29 m profile
  · exact entryLow_accepts_30 m profile
  · exact entryLow_accepts_31 m profile
  · exact entryLow_accepts_32 m profile
  · exact entryLow_accepts_33 m profile
  · exact entryLow_accepts_34 m profile
  · exact entryLow_accepts_35 m profile
  · exact entryLow_accepts_36 m profile
  · exact entryLow_accepts_37 m profile
  · exact entryLow_accepts_38 m profile
  · exact entryLow_accepts_39 m profile
  · exact entryLow_accepts_40 m profile
  · exact entryLow_accepts_41 m profile
  · exact entryLow_accepts_42 m profile
  · exact entryLow_accepts_43 m profile
  · exact entryLow_accepts_44 m profile
  · exact entryLow_accepts_45 m profile
  · exact entryLow_accepts_46 m profile
  · exact False.elim ‹False›

#print axioms entryLow_decode_at
end AES128GHASH.RV64

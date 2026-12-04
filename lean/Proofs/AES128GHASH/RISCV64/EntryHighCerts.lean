import Proofs.AES128GHASH.RISCV64.NativeSite

namespace AES128GHASH.RV64

open Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

-- Linked offset 0x9a
private theorem entryHigh_accepts_47 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 47 := by
  sail_decode32 (0x5c803#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 47)

-- Linked offset 0x9e
private theorem entryHigh_accepts_48 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 48 := by
  sail_decode16 (0x822#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 48)

-- Linked offset 0xa0
private theorem entryHigh_accepts_49 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 49 := by
  sail_decode32 (0x15cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 49)

-- Linked offset 0xa4
private theorem entryHigh_accepts_50 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 50 := by
  sail_decode32 (0x1f86833#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 50)

-- Linked offset 0xa8
private theorem entryHigh_accepts_51 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 51 := by
  sail_decode16 (0x822#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 51)

-- Linked offset 0xaa
private theorem entryHigh_accepts_52 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 52 := by
  sail_decode32 (0x25cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 52)

-- Linked offset 0xae
private theorem entryHigh_accepts_53 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 53 := by
  sail_decode32 (0x1f86833#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 53)

-- Linked offset 0xb2
private theorem entryHigh_accepts_54 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 54 := by
  sail_decode16 (0x822#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 54)

-- Linked offset 0xb4
private theorem entryHigh_accepts_55 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 55 := by
  sail_decode32 (0x35cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 55)

-- Linked offset 0xb8
private theorem entryHigh_accepts_56 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 56 := by
  sail_decode32 (0x1f86833#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 56)

-- Linked offset 0xbc
private theorem entryHigh_accepts_57 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 57 := by
  sail_decode16 (0x822#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 57)

-- Linked offset 0xbe
private theorem entryHigh_accepts_58 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 58 := by
  sail_decode32 (0x45cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 58)

-- Linked offset 0xc2
private theorem entryHigh_accepts_59 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 59 := by
  sail_decode32 (0x1f86833#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 59)

-- Linked offset 0xc6
private theorem entryHigh_accepts_60 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 60 := by
  sail_decode16 (0x822#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 60)

-- Linked offset 0xc8
private theorem entryHigh_accepts_61 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 61 := by
  sail_decode32 (0x55cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 61)

-- Linked offset 0xcc
private theorem entryHigh_accepts_62 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 62 := by
  sail_decode32 (0x1f86833#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 62)

-- Linked offset 0xd0
private theorem entryHigh_accepts_63 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 63 := by
  sail_decode16 (0x822#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 63)

-- Linked offset 0xd2
private theorem entryHigh_accepts_64 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 64 := by
  sail_decode32 (0x65cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 64)

-- Linked offset 0xd6
private theorem entryHigh_accepts_65 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 65 := by
  sail_decode32 (0x1f86833#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 65)

-- Linked offset 0xda
private theorem entryHigh_accepts_66 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 66 := by
  sail_decode16 (0x822#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 66)

-- Linked offset 0xdc
private theorem entryHigh_accepts_67 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 67 := by
  sail_decode32 (0x75cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 67)

-- Linked offset 0xe0
private theorem entryHigh_accepts_68 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 68 := by
  sail_decode32 (0x1f86833#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 68)

-- Linked offset 0xe4
private theorem entryHigh_accepts_69 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 69 := by
  sail_decode32 (0x85c883#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 69)

-- Linked offset 0xe8
private theorem entryHigh_accepts_70 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 70 := by
  sail_decode16 (0x8a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 70)

-- Linked offset 0xea
private theorem entryHigh_accepts_71 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 71 := by
  sail_decode32 (0x95cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 71)

-- Linked offset 0xee
private theorem entryHigh_accepts_72 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 72 := by
  sail_decode32 (0x1f8e8b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 72)

-- Linked offset 0xf2
private theorem entryHigh_accepts_73 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 73 := by
  sail_decode16 (0x8a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 73)

-- Linked offset 0xf4
private theorem entryHigh_accepts_74 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 74 := by
  sail_decode32 (0xa5cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 74)

-- Linked offset 0xf8
private theorem entryHigh_accepts_75 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 75 := by
  sail_decode32 (0x1f8e8b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 75)

-- Linked offset 0xfc
private theorem entryHigh_accepts_76 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 76 := by
  sail_decode16 (0x8a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 76)

-- Linked offset 0xfe
private theorem entryHigh_accepts_77 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 77 := by
  sail_decode32 (0xb5cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 77)

-- Linked offset 0x102
private theorem entryHigh_accepts_78 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 78 := by
  sail_decode32 (0x1f8e8b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 78)

-- Linked offset 0x106
private theorem entryHigh_accepts_79 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 79 := by
  sail_decode16 (0x8a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 79)

-- Linked offset 0x108
private theorem entryHigh_accepts_80 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 80 := by
  sail_decode32 (0xc5cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 80)

-- Linked offset 0x10c
private theorem entryHigh_accepts_81 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 81 := by
  sail_decode32 (0x1f8e8b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 81)

-- Linked offset 0x110
private theorem entryHigh_accepts_82 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 82 := by
  sail_decode16 (0x8a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 82)

-- Linked offset 0x112
private theorem entryHigh_accepts_83 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 83 := by
  sail_decode32 (0xd5cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 83)

-- Linked offset 0x116
private theorem entryHigh_accepts_84 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 84 := by
  sail_decode32 (0x1f8e8b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 84)

-- Linked offset 0x11a
private theorem entryHigh_accepts_85 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 85 := by
  sail_decode16 (0x8a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 85)

-- Linked offset 0x11c
private theorem entryHigh_accepts_86 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 86 := by
  sail_decode32 (0xe5cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 86)

-- Linked offset 0x120
private theorem entryHigh_accepts_87 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 87 := by
  sail_decode32 (0x1f8e8b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 87)

-- Linked offset 0x124
private theorem entryHigh_accepts_88 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 88 := by
  sail_decode16 (0x8a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 88)

-- Linked offset 0x126
private theorem entryHigh_accepts_89 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 89 := by
  sail_decode32 (0xf5cf83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 89)

-- Linked offset 0x12a
private theorem entryHigh_accepts_90 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 90 := by
  sail_decode32 (0x1f8e8b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 90)

-- Linked offset 0x12e
private theorem entryHigh_accepts_91 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 91 := by
  sail_decode16 (0x5485#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 91)

-- Linked offset 0x130
private theorem entryHigh_accepts_92 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 92 := by
  sail_decode16 (0x14e2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 92)

def entryHighChunkIndexes : List Nat := [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]

theorem entryHigh_decode_at (m : RegisterMachine) (profile : DecodeProfile m) (i : Nat)
    (member : i ∈ entryHighChunkIndexes) : DecodeAtIndex m i := by
  simp only [entryHighChunkIndexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact entryHigh_accepts_47 m profile
  · exact entryHigh_accepts_48 m profile
  · exact entryHigh_accepts_49 m profile
  · exact entryHigh_accepts_50 m profile
  · exact entryHigh_accepts_51 m profile
  · exact entryHigh_accepts_52 m profile
  · exact entryHigh_accepts_53 m profile
  · exact entryHigh_accepts_54 m profile
  · exact entryHigh_accepts_55 m profile
  · exact entryHigh_accepts_56 m profile
  · exact entryHigh_accepts_57 m profile
  · exact entryHigh_accepts_58 m profile
  · exact entryHigh_accepts_59 m profile
  · exact entryHigh_accepts_60 m profile
  · exact entryHigh_accepts_61 m profile
  · exact entryHigh_accepts_62 m profile
  · exact entryHigh_accepts_63 m profile
  · exact entryHigh_accepts_64 m profile
  · exact entryHigh_accepts_65 m profile
  · exact entryHigh_accepts_66 m profile
  · exact entryHigh_accepts_67 m profile
  · exact entryHigh_accepts_68 m profile
  · exact entryHigh_accepts_69 m profile
  · exact entryHigh_accepts_70 m profile
  · exact entryHigh_accepts_71 m profile
  · exact entryHigh_accepts_72 m profile
  · exact entryHigh_accepts_73 m profile
  · exact entryHigh_accepts_74 m profile
  · exact entryHigh_accepts_75 m profile
  · exact entryHigh_accepts_76 m profile
  · exact entryHigh_accepts_77 m profile
  · exact entryHigh_accepts_78 m profile
  · exact entryHigh_accepts_79 m profile
  · exact entryHigh_accepts_80 m profile
  · exact entryHigh_accepts_81 m profile
  · exact entryHigh_accepts_82 m profile
  · exact entryHigh_accepts_83 m profile
  · exact entryHigh_accepts_84 m profile
  · exact entryHigh_accepts_85 m profile
  · exact entryHigh_accepts_86 m profile
  · exact entryHigh_accepts_87 m profile
  · exact entryHigh_accepts_88 m profile
  · exact entryHigh_accepts_89 m profile
  · exact entryHigh_accepts_90 m profile
  · exact entryHigh_accepts_91 m profile
  · exact entryHigh_accepts_92 m profile
  · exact False.elim ‹False›

#print axioms entryHigh_decode_at
end AES128GHASH.RV64

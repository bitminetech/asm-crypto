import Proofs.AES128GHASH.RISCV64.NativeSite

namespace AES128GHASH.RV64

open Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

-- Linked offset 0x15c
private theorem blockLow_accepts_107 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 107 := by
  sail_decode32 (0x64283#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 107)

-- Linked offset 0x160
private theorem blockLow_accepts_108 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 108 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 108)

-- Linked offset 0x162
private theorem blockLow_accepts_109 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 109 := by
  sail_decode32 (0x164f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 109)

-- Linked offset 0x166
private theorem blockLow_accepts_110 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 110 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 110)

-- Linked offset 0x16a
private theorem blockLow_accepts_111 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 111 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 111)

-- Linked offset 0x16c
private theorem blockLow_accepts_112 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 112 := by
  sail_decode32 (0x264f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 112)

-- Linked offset 0x170
private theorem blockLow_accepts_113 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 113 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 113)

-- Linked offset 0x174
private theorem blockLow_accepts_114 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 114 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 114)

-- Linked offset 0x176
private theorem blockLow_accepts_115 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 115 := by
  sail_decode32 (0x364f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 115)

-- Linked offset 0x17a
private theorem blockLow_accepts_116 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 116 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 116)

-- Linked offset 0x17e
private theorem blockLow_accepts_117 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 117 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 117)

-- Linked offset 0x180
private theorem blockLow_accepts_118 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 118 := by
  sail_decode32 (0x464f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 118)

-- Linked offset 0x184
private theorem blockLow_accepts_119 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 119 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 119)

-- Linked offset 0x188
private theorem blockLow_accepts_120 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 120 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 120)

-- Linked offset 0x18a
private theorem blockLow_accepts_121 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 121 := by
  sail_decode32 (0x564f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 121)

-- Linked offset 0x18e
private theorem blockLow_accepts_122 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 122 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 122)

-- Linked offset 0x192
private theorem blockLow_accepts_123 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 123 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 123)

-- Linked offset 0x194
private theorem blockLow_accepts_124 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 124 := by
  sail_decode32 (0x664f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 124)

-- Linked offset 0x198
private theorem blockLow_accepts_125 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 125 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 125)

-- Linked offset 0x19c
private theorem blockLow_accepts_126 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 126 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 126)

-- Linked offset 0x19e
private theorem blockLow_accepts_127 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 127 := by
  sail_decode32 (0x764f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 127)

-- Linked offset 0x1a2
private theorem blockLow_accepts_128 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 128 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 128)

-- Linked offset 0x1a6
private theorem blockLow_accepts_129 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 129 := by
  sail_decode32 (0x574733#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 129)

-- Linked offset 0x1aa
private theorem blockLow_accepts_130 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 130 := by
  sail_decode32 (0x864283#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 130)

-- Linked offset 0x1ae
private theorem blockLow_accepts_131 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 131 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 131)

-- Linked offset 0x1b0
private theorem blockLow_accepts_132 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 132 := by
  sail_decode32 (0x964f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 132)

-- Linked offset 0x1b4
private theorem blockLow_accepts_133 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 133 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 133)

-- Linked offset 0x1b8
private theorem blockLow_accepts_134 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 134 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 134)

-- Linked offset 0x1ba
private theorem blockLow_accepts_135 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 135 := by
  sail_decode32 (0xa64f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 135)

-- Linked offset 0x1be
private theorem blockLow_accepts_136 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 136 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 136)

-- Linked offset 0x1c2
private theorem blockLow_accepts_137 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 137 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 137)

-- Linked offset 0x1c4
private theorem blockLow_accepts_138 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 138 := by
  sail_decode32 (0xb64f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 138)

-- Linked offset 0x1c8
private theorem blockLow_accepts_139 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 139 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 139)

def blockLowChunkIndexes : List Nat := [107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139]

theorem blockLow_decode_at (m : RegisterMachine) (profile : DecodeProfile m) (i : Nat)
    (member : i ∈ blockLowChunkIndexes) : DecodeAtIndex m i := by
  simp only [blockLowChunkIndexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact blockLow_accepts_107 m profile
  · exact blockLow_accepts_108 m profile
  · exact blockLow_accepts_109 m profile
  · exact blockLow_accepts_110 m profile
  · exact blockLow_accepts_111 m profile
  · exact blockLow_accepts_112 m profile
  · exact blockLow_accepts_113 m profile
  · exact blockLow_accepts_114 m profile
  · exact blockLow_accepts_115 m profile
  · exact blockLow_accepts_116 m profile
  · exact blockLow_accepts_117 m profile
  · exact blockLow_accepts_118 m profile
  · exact blockLow_accepts_119 m profile
  · exact blockLow_accepts_120 m profile
  · exact blockLow_accepts_121 m profile
  · exact blockLow_accepts_122 m profile
  · exact blockLow_accepts_123 m profile
  · exact blockLow_accepts_124 m profile
  · exact blockLow_accepts_125 m profile
  · exact blockLow_accepts_126 m profile
  · exact blockLow_accepts_127 m profile
  · exact blockLow_accepts_128 m profile
  · exact blockLow_accepts_129 m profile
  · exact blockLow_accepts_130 m profile
  · exact blockLow_accepts_131 m profile
  · exact blockLow_accepts_132 m profile
  · exact blockLow_accepts_133 m profile
  · exact blockLow_accepts_134 m profile
  · exact blockLow_accepts_135 m profile
  · exact blockLow_accepts_136 m profile
  · exact blockLow_accepts_137 m profile
  · exact blockLow_accepts_138 m profile
  · exact blockLow_accepts_139 m profile
  · exact False.elim ‹False›

#print axioms blockLow_decode_at
end AES128GHASH.RV64

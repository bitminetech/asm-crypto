import Proofs.AES128GHASH.RISCV64.NativeSite

namespace AES128GHASH.RV64

open Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

-- Linked offset 0x1cc
private theorem blockHigh_accepts_140 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 140 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 140)

-- Linked offset 0x1ce
private theorem blockHigh_accepts_141 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 141 := by
  sail_decode32 (0xc64f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 141)

-- Linked offset 0x1d2
private theorem blockHigh_accepts_142 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 142 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 142)

-- Linked offset 0x1d6
private theorem blockHigh_accepts_143 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 143 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 143)

-- Linked offset 0x1d8
private theorem blockHigh_accepts_144 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 144 := by
  sail_decode32 (0xd64f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 144)

-- Linked offset 0x1dc
private theorem blockHigh_accepts_145 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 145 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 145)

-- Linked offset 0x1e0
private theorem blockHigh_accepts_146 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 146 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 146)

-- Linked offset 0x1e2
private theorem blockHigh_accepts_147 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 147 := by
  sail_decode32 (0xe64f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 147)

-- Linked offset 0x1e6
private theorem blockHigh_accepts_148 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 148 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 148)

-- Linked offset 0x1ea
private theorem blockHigh_accepts_149 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 149 := by
  sail_decode16 (0x2a2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 149)

-- Linked offset 0x1ec
private theorem blockHigh_accepts_150 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 150 := by
  sail_decode32 (0xf64f83#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 150)

-- Linked offset 0x1f0
private theorem blockHigh_accepts_151 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 151 := by
  sail_decode32 (0x1f2e2b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 151)

-- Linked offset 0x1f4
private theorem blockHigh_accepts_152 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 152 := by
  sail_decode32 (0x57c7b3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 152)

-- Linked offset 0x1f8
private theorem blockHigh_accepts_153 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 153 := by
  sail_decode16 (0x641#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 153)

-- Linked offset 0x1fa
private theorem blockHigh_accepts_154 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 154 := by
  sail_decode16 (0x16c1#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 154)

-- Linked offset 0x1fc
private theorem blockHigh_accepts_155 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 155 := by
  sail_decode16 (0x4301#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 155)

-- Linked offset 0x1fe
private theorem blockHigh_accepts_156 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 156 := by
  sail_decode16 (0x4381#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 156)

-- Linked offset 0x200
private theorem blockHigh_accepts_157 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 157 := by
  sail_decode16 (0x8e42#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 157)

-- Linked offset 0x202
private theorem blockHigh_accepts_158 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 158 := by
  sail_decode16 (0x8ec6#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 158)

-- Linked offset 0x204
private theorem blockHigh_accepts_159 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 159 := by
  sail_decode32 (0x8000413#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 159)

def blockHighChunkIndexes : List Nat := [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]

theorem blockHigh_decode_at (m : RegisterMachine) (profile : DecodeProfile m) (i : Nat)
    (member : i ∈ blockHighChunkIndexes) : DecodeAtIndex m i := by
  simp only [blockHighChunkIndexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact blockHigh_accepts_140 m profile
  · exact blockHigh_accepts_141 m profile
  · exact blockHigh_accepts_142 m profile
  · exact blockHigh_accepts_143 m profile
  · exact blockHigh_accepts_144 m profile
  · exact blockHigh_accepts_145 m profile
  · exact blockHigh_accepts_146 m profile
  · exact blockHigh_accepts_147 m profile
  · exact blockHigh_accepts_148 m profile
  · exact blockHigh_accepts_149 m profile
  · exact blockHigh_accepts_150 m profile
  · exact blockHigh_accepts_151 m profile
  · exact blockHigh_accepts_152 m profile
  · exact blockHigh_accepts_153 m profile
  · exact blockHigh_accepts_154 m profile
  · exact blockHigh_accepts_155 m profile
  · exact blockHigh_accepts_156 m profile
  · exact blockHigh_accepts_157 m profile
  · exact blockHigh_accepts_158 m profile
  · exact blockHigh_accepts_159 m profile
  · exact False.elim ‹False›

#print axioms blockHigh_decode_at
end AES128GHASH.RV64

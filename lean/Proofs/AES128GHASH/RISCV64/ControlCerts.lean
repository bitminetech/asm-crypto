import Proofs.AES128GHASH.RISCV64.NativeSite

namespace AES128GHASH.RV64

open Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

-- Linked offset 0x132
private theorem control_accepts_93 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 93 := by
  sail_decode32 (0x12068063#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 93)

-- Linked offset 0x136
private theorem control_accepts_94 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 94 := by
  sail_decode16 (0x42c1#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 94)

-- Linked offset 0x138
private theorem control_accepts_95 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 95 := by
  sail_decode32 (0x256f263#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 95)

-- Linked offset 0x13c
private theorem control_accepts_96 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 96 := by
  sail_decode16 (0xe002#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 96)

-- Linked offset 0x13e
private theorem control_accepts_97 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 97 := by
  sail_decode16 (0xe402#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 97)

-- Linked offset 0x140
private theorem control_accepts_98 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 98 := by
  sail_decode16 (0x4281#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 98)

-- Linked offset 0x142
private theorem control_accepts_99 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 99 := by
  sail_decode32 (0x560333#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 99)

-- Linked offset 0x146
private theorem control_accepts_100 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 100 := by
  sail_decode32 (0x34383#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 100)

-- Linked offset 0x14a
private theorem control_accepts_101 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 101 := by
  sail_decode32 (0x510333#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 101)

-- Linked offset 0x14e
private theorem control_accepts_102 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 102 := by
  sail_decode32 (0x730023#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 102)

-- Linked offset 0x152
private theorem control_accepts_103 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 103 := by
  sail_decode16 (0x285#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 103)

-- Linked offset 0x154
private theorem control_accepts_104 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 104 := by
  sail_decode32 (0xfed2e7e3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 104)

-- Linked offset 0x158
private theorem control_accepts_105 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 105 := by
  sail_decode16 (0x860a#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 105)

-- Linked offset 0x15a
private theorem control_accepts_106 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 106 := by
  sail_decode16 (0x46c1#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 106)

def controlChunkIndexes : List Nat := [93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106]

theorem control_decode_at (m : RegisterMachine) (profile : DecodeProfile m) (i : Nat)
    (member : i ∈ controlChunkIndexes) : DecodeAtIndex m i := by
  simp only [controlChunkIndexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact control_accepts_93 m profile
  · exact control_accepts_94 m profile
  · exact control_accepts_95 m profile
  · exact control_accepts_96 m profile
  · exact control_accepts_97 m profile
  · exact control_accepts_98 m profile
  · exact control_accepts_99 m profile
  · exact control_accepts_100 m profile
  · exact control_accepts_101 m profile
  · exact control_accepts_102 m profile
  · exact control_accepts_103 m profile
  · exact control_accepts_104 m profile
  · exact control_accepts_105 m profile
  · exact control_accepts_106 m profile
  · exact False.elim ‹False›

#print axioms control_decode_at
end AES128GHASH.RV64

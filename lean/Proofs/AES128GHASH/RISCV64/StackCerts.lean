import Proofs.AES128GHASH.RISCV64.NativeSite

namespace AES128GHASH.RV64

open Crypto.RISCV64.SailPort

set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem stack_accepts_0 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 0 := by
  sail_decode16 (0x1101#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 0)

private theorem stack_accepts_1 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 1 := by
  sail_decode16 (0xe822#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 1)

private theorem stack_accepts_2 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 2 := by
  sail_decode16 (0xec26#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 2)

private theorem stack_accepts_214 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 214 := by
  sail_decode16 (0x6442#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 214)

private theorem stack_accepts_215 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 215 := by
  sail_decode16 (0x64e2#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 215)

private theorem stack_accepts_216 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 216 := by
  sail_decode16 (0x6105#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 216)

private theorem stack_accepts_217 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 217 := by
  sail_decode16 (0x8082#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 217)

def stackChunkIndexes : List Nat := [0, 1, 2, 214, 215, 216, 217]

theorem stack_decode_at (m : RegisterMachine) (profile : DecodeProfile m) (i : Nat)
    (member : i ∈ stackChunkIndexes) : DecodeAtIndex m i := by
  simp only [stackChunkIndexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact stack_accepts_0 m profile
  · exact stack_accepts_1 m profile
  · exact stack_accepts_2 m profile
  · exact stack_accepts_214 m profile
  · exact stack_accepts_215 m profile
  · exact stack_accepts_216 m profile
  · exact stack_accepts_217 m profile
  · exact False.elim ‹False›

#print axioms stack_decode_at
end AES128GHASH.RV64

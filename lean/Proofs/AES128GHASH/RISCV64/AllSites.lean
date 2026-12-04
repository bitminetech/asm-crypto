import Proofs.AES128GHASH.RISCV64.StackCerts
import Proofs.AES128GHASH.RISCV64.EntryLowCerts
import Proofs.AES128GHASH.RISCV64.EntryHighCerts
import Proofs.AES128GHASH.RISCV64.ControlCerts
import Proofs.AES128GHASH.RISCV64.BlockLowCerts
import Proofs.AES128GHASH.RISCV64.BlockHighCerts
import Proofs.AES128GHASH.RISCV64.ResultCerts

namespace AES128GHASH.RV64

open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes)

private def indexGroups : List (List Nat) :=
  [stackChunkIndexes.take 3, entryLowChunkIndexes, entryHighChunkIndexes,
    controlChunkIndexes, blockLowChunkIndexes, blockHighChunkIndexes, cycleChunkIndexes,
    resultChunkIndexes, stackChunkIndexes.drop 3]

private theorem all_indexes : List.range imageBytes.length = indexGroups.flatten := by decide +kernel

theorem linked_decode_at (m : RegisterMachine) (profile : DecodeProfile m)
    (i : Nat) (inside : i < imageBytes.length) : DecodeAtIndex m i := by
  have member := List.mem_range.mpr inside
  rw [all_indexes] at member
  obtain ⟨group, groupMember, indexMember⟩ := List.mem_flatten.mp member
  simp only [indexGroups, List.mem_cons, List.not_mem_nil, or_false] at groupMember
  rcases groupMember with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stack_decode_at m profile i (List.mem_of_mem_take indexMember)
  · exact entryLow_decode_at m profile i indexMember
  · exact entryHigh_decode_at m profile i indexMember
  · exact control_decode_at m profile i indexMember
  · exact blockLow_decode_at m profile i indexMember
  · exact blockHigh_decode_at m profile i indexMember
  · exact cycle_decode_at m profile i indexMember
  · exact result_decode_at m profile i indexMember
  · exact stack_decode_at m profile i (List.mem_of_mem_drop indexMember)

theorem linked_site_decode {off : Nat} {op : GhashOp}
    (site : DecodedBytes decodeGhash GhashOp.width imageBytes 0 off op)
    (m : RegisterMachine) (profile : DecodeProfile m) : DecodeAtIndex m site.before.length := by
  apply linked_decode_at m profile
  let before := site.before
  let current := site.bytes
  let after := site.after
  have partition : imageBytes = before ++ current :: after := site.partition
  change before.length < imageBytes.length
  rw [partition]
  simp

#print axioms linked_site_decode
end AES128GHASH.RV64

import Proofs.AES128GHASH.RISCV64.Linked
import Models.RISCV64SailDecodeChunks

namespace AES128GHASH.RV64

open Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

abbrev DecodeAtIndex (s : RegisterMachine) (i : Nat) :=
  ChunkImageDecodeAt projectGhash decodeGhash imageBytes s i

private theorem accepts_160 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 160 := by
  sail_decode32 (0x43f75f13#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 160)

private theorem accepts_161 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 161 := by
  sail_decode16 (0x706#16) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 161)

private theorem accepts_162 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 162 := by
  sail_decode32 (0x3f7d293#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 162)

private theorem accepts_163 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 163 := by
  sail_decode32 (0x576733#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 163)

private theorem accepts_164 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 164 := by
  sail_decode16 (0x786#16) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 164)

private theorem accepts_165 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 165 := by
  sail_decode32 (0x1ee72b3#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 165)

private theorem accepts_166 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 166 := by
  sail_decode32 (0x534333#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 166)

private theorem accepts_167 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 167 := by
  sail_decode32 (0x1eef2b3#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 167)

private theorem accepts_168 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 168 := by
  sail_decode32 (0x53c3b3#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 168)

private theorem accepts_169 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 169 := by
  sail_decode32 (0x1eff13#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 169)

private theorem accepts_170 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 170 := by
  sail_decode32 (0x41e00f33#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 170)

private theorem accepts_171 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 171 := by
  sail_decode32 (0x3fe1293#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 171)

private theorem accepts_172 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 172 := by
  sail_decode32 (0x1ede93#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 172)

private theorem accepts_173 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 173 := by
  sail_decode32 (0x5eeeb3#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 173)

private theorem accepts_174 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 174 := by
  sail_decode32 (0x1e5e13#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 174)

private theorem accepts_175 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 175 := by
  sail_decode32 (0x1e4f2b3#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 175)

private theorem accepts_176 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 176 := by
  sail_decode32 (0x5e4e33#32) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 176)

private theorem accepts_177 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 177 := by
  sail_decode16 (0x147d#16) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 177)

private theorem accepts_178 (s : RegisterMachine) (profile : DecodeProfile s) : DecodeAtIndex s 178 := by
  sail_decode16 (0xfc5d#16) in s under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 178)

def cycleChunkIndexes : List Nat := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178]

theorem cycle_decode_at (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (member : i ∈ cycleChunkIndexes) : DecodeAtIndex s i := by
  simp only [cycleChunkIndexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact accepts_160 s profile
  · exact accepts_161 s profile
  · exact accepts_162 s profile
  · exact accepts_163 s profile
  · exact accepts_164 s profile
  · exact accepts_165 s profile
  · exact accepts_166 s profile
  · exact accepts_167 s profile
  · exact accepts_168 s profile
  · exact accepts_169 s profile
  · exact accepts_170 s profile
  · exact accepts_171 s profile
  · exact accepts_172 s profile
  · exact accepts_173 s profile
  · exact accepts_174 s profile
  · exact accepts_175 s profile
  · exact accepts_176 s profile
  · exact accepts_177 s profile
  · exact accepts_178 s profile
  · exact False.elim ‹False›

theorem cycle_indexes_complete :
    (List.range imageBytes.length).filter (fun i =>
      decide (0x208 ≤ Crypto.Keccak256.byteLength (imageBytes.take i) ∧
        Crypto.Keccak256.byteLength (imageBytes.take i) < 0x24c)) = cycleChunkIndexes :=
  by decide +kernel

theorem cycle_site_decode {off : Nat} {op : GhashOp}
    (site : Crypto.Keccak256.DecodedBytes decodeGhash GhashOp.width imageBytes 0 off op)
    (lower : 0x208 ≤ off) (upper : off < 0x24c) (s : RegisterMachine) (profile : DecodeProfile s) :
    DecodeAtIndex s site.before.length := by
  apply cycle_decode_at s profile
  rw [← cycle_indexes_complete, List.mem_filter]
  let before := site.before
  let current := site.bytes
  let after := site.after
  have partition : imageBytes = before ++ current :: after := site.partition
  have address : Crypto.Keccak256.byteLength before = off := by
    simpa only [Nat.zero_add] using site.address.symm
  have whole : before.length < imageBytes.length := by rw [partition]; simp
  have prefixBytes : imageBytes.take before.length = before := by
    rw [partition]
    simp
  change before.length ∈ List.range imageBytes.length ∧ _
  refine ⟨List.mem_range.mpr whole, ?_⟩
  apply decide_eq_true
  change 0x208 ≤ Crypto.Keccak256.byteLength (imageBytes.take before.length) ∧
    Crypto.Keccak256.byteLength (imageBytes.take before.length) < 0x24c
  rw [prefixBytes, address]
  exact ⟨lower, upper⟩

#print axioms cycle_decode_at
end AES128GHASH.RV64

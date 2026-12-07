import Proofs.P256PointLoad.WordMemory

namespace Crypto.P256.PointLoad

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

set_option maxRecDepth 17000
set_option maxHeartbeats 3000000

attribute [local irreducible] Arm64.Memory.read64 Arm64.Memory.write64

def copyLimbs (mem : Arm64.Memory) (source target : BitVec 64) : Arm64.Memory :=
  ([0, 8, 16, 24] : List Nat).foldl
    (fun m i => m.write64 (target + BitVec.ofNat 64 i) (m.read64 (source + BitVec.ofNat 64 i))) mem

theorem copy_limbs_effect (mem : Arm64.Memory) (source target : Region) (sourceValid : source.Valid)
    (targetValid : target.Valid) (sourceSize : source.bytes = 32) (targetSize : target.bytes = 32)
    (separate : target.Disjoint source) :
    copyLimbs mem source.base target.base = writeLimbs mem target.base (readLimbs mem source.base) := by
  let words := readLimbs mem source.base
  have same (count : Nat) (limit : count ≤ 4) (off : Nat) (fits : off + 8 ≤ 32) :
      (writeWords mem target.base (wordAt words) count).read64 (source.base + BitVec.ofNat 64 off) =
        mem.read64 (source.base + BitVec.ofNat 64 off) := by
    refine read_word_on (left := writeWords mem target.base (wordAt words) count)
      (right := mem) sourceValid ?_ off (by omega)
    intro p inside
    have notTarget := fun overlap => separate p ⟨overlap, inside⟩
    have delta := caller_outside_delta target targetValid p notTarget
    exact writeWords_outside _ _ _ _ p (by omega)
  have at8 := same 1 (by decide) 8 (by decide)
  have at16 := same 2 (by decide) 16 (by decide)
  have at24 := same 3 (by decide) 24 (by decide)
  simp only [writeWords, wordAt, words, readLimbs, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at at8
  simp only [copyLimbs, List.foldl_cons, List.foldl_nil, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  rw [at8]
  have prefix2 : writeWords mem target.base (wordAt words) 2 =
      (mem.write64 target.base (mem.read64 source.base)).write64 (target.base + 8#64) (mem.read64 (source.base + 8#64)) := by
    simp only [writeWords, wordAt, words, readLimbs, Nat.mul_zero, Nat.mul_one, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  rw [← prefix2, at16]
  have prefix3 : writeWords mem target.base (wordAt words) 3 =
      (writeWords mem target.base (wordAt words) 2).write64 (target.base + 16#64) (mem.read64 (source.base + 16#64)) := rfl
  rw [← prefix3, at24]
  rfl

end Crypto.P256.PointLoad

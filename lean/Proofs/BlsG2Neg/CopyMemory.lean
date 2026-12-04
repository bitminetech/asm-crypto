import Proofs.BlsG1Neg.CopyMemory

namespace Crypto.BlsG2Neg

open Crypto.Baseline
open Crypto.ARM64.Imported (address_delta)
open Crypto.BlsG1Neg (copiedMemory copyRegion copied_words_memory)
open Crypto.HMACSHA256.ARM64 (Addr writeWords writeWords_outside read64_eq_of_cells)

private theorem copied_last (n : Nat) (m : Arm64.Memory) (src dst : Addr) :
    copiedMemory (n + 1) m src dst =
      (copiedMemory n m src dst).write64 (dst + BitVec.ofNat 64 (8 * n))
        ((copiedMemory n m src dst).read64 (src + BitVec.ofNat 64 (8 * n))) := by
  induction n generalizing m src dst with
  | zero => simp [copiedMemory]
  | succ n ih =>
    let next := m.write64 dst (m.read64 src)
    change copiedMemory (n + 1) next (src + 8#64) (dst + 8#64) =
      (copiedMemory n next (src + 8#64) (dst + 8#64)).write64
        (dst + BitVec.ofNat 64 (8 * (n + 1)))
        ((copiedMemory n next (src + 8#64) (dst + 8#64)).read64
          (src + BitVec.ofNat 64 (8 * (n + 1))))
    rw [ih, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_comm (8#64) (BitVec.ofNat 64 (8 * n))]

/-- In-place copying writes the original bytes, including the machine model's
    normal write effects on those cells. Each source word remains untouched
    until its own load. -/
private theorem copied_words_in_place (n : Nat) (m : Arm64.Memory) (base : Addr)
    (valid : (copyRegion base n).Valid) :
    copiedMemory n m base base =
      writeWords m base (fun i => m.read64 (base + BitVec.ofNat 64 (8 * i))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have priorValid : (copyRegion base n).Valid := by
      change base.toNat + 8 * (n + 1) ≤ 2 ^ 64 at valid
      change base.toNat + 8 * n ≤ 2 ^ 64
      omega
    have source : (copiedMemory n m base base).read64 (base + BitVec.ofNat 64 (8 * n)) =
        m.read64 (base + BitVec.ofNat 64 (8 * n)) := by
      apply read64_eq_of_cells
      intro j
      let p := base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j.val
      have outside : 8 * n ≤ (p - base).toNat := by
        have fit := valid
        change base.toNat + 8 * (n + 1) ≤ 2 ^ 64 at fit
        have h := j.isLt
        have small : 8 * n + j.val < 2 ^ 64 := by omega
        change 8 * n ≤ (base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j.val - base).toNat
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
        omega
      change (copiedMemory n m base base).cells p = m.cells p
      rw [ih priorValid]
      exact writeWords_outside _ _ _ _ _ outside
    rw [copied_last, source, ih priorValid]
    rfl

theorem copied_words_memory_of_alias (n : Nat) (m : Arm64.Memory) (src dst : Addr)
    (srcValid : (copyRegion src n).Valid) (dstValid : (copyRegion dst n).Valid)
    (sameOrDisjoint : src = dst ∨ (copyRegion src n).Disjoint (copyRegion dst n)) :
    copiedMemory n m src dst =
      writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) n := by
  rcases sameOrDisjoint with rfl | separate
  · exact copied_words_in_place n m src srcValid
  · exact copied_words_memory n m src dst srcValid dstValid separate

end Crypto.BlsG2Neg

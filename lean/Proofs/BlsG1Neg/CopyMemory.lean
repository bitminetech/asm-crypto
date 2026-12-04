import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.BlsG1Neg

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (Addr writeWords writeWords_outside read64_eq_of_cells)

def copiedMemory : Nat → Arm64.Memory → Addr → Addr → Arm64.Memory
  | 0, memory, _, _ => memory
  | n + 1, memory, src, dst =>
      copiedMemory n (memory.write64 dst (memory.read64 src)) (src + 8#64) (dst + 8#64)

def copyRegion (base : Addr) (n : Nat) : Region := ⟨base, 8 * n⟩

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


theorem copied_words_memory (n : Nat) (m : Arm64.Memory) (src dst : Addr)
    (srcValid : (copyRegion src n).Valid) (dstValid : (copyRegion dst n).Valid)
    (separate : (copyRegion src n).Disjoint (copyRegion dst n)) :
    copiedMemory n m src dst =
      writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have shrink (base p : Addr) (h : (copyRegion base n).Contains p) :
        (copyRegion base (n + 1)).Contains p := by
      change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 8 * n at h
      change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 8 * (n + 1)
      omega
    have valid (base : Addr) (h : (copyRegion base (n + 1)).Valid) :
        (copyRegion base n).Valid := by
      change base.toNat + 8 * (n + 1) ≤ 2 ^ 64 at h
      change base.toNat + 8 * n ≤ 2 ^ 64
      omega
    let prior := copiedMemory n m src dst
    have before : prior =
        writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) n :=
      ih (valid _ srcValid) (valid _ dstValid) (fun p h => separate p ⟨shrink _ _ h.1, shrink _ _ h.2⟩)
    have source : prior.read64 (src + BitVec.ofNat 64 (8 * n)) =
        m.read64 (src + BitVec.ofNat 64 (8 * n)) := by
      apply read64_eq_of_cells
      intro j
      let p := src + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j.val
      have contains : (copyRegion src (n + 1)).Contains p := by
        dsimp [p]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ srcValid _ (by
          change 8 * n + j.val < 8 * (n + 1)
          have := j.isLt
          omega)
      have outside := caller_outside_delta _ (valid _ dstValid) p
        (fun h => separate p ⟨contains, shrink _ _ h⟩)
      change prior.cells p = m.cells p
      rw [before]
      exact writeWords_outside _ _ _ _ _ (by change 8 * n ≤ (p - dst).toNat at outside; omega)
    rw [copied_last]
    change prior.write64 _ (prior.read64 _) = _
    rw [source, before]
    rfl

theorem written_cells_outside {m : Arm64.Memory} {dst p : Addr} {n : Nat} (words : Nat → Addr)
    (valid : (copyRegion dst n).Valid) (outside : ¬(copyRegion dst n).Contains p) :
    (writeWords m dst words n).cells p = m.cells p := by
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid _ outside)

theorem disjoint_words_unchanged {m : Arm64.Memory} {src dst : Addr} {n size : Nat}
    (words : Nat → Addr) (source : (copyRegion src size).Valid) (target : (copyRegion dst n).Valid)
    (disjoint : (copyRegion src size).Disjoint (copyRegion dst n)) (i : Fin size) :
    (writeWords m dst words n).read64 (src + BitVec.ofNat 64 (8 * i.val)) =
      m.read64 (src + BitVec.ofNat 64 (8 * i.val)) := by
  apply read64_eq_of_cells
  intro j
  apply written_cells_outside words target
  intro write
  apply disjoint _ ⟨?_, write⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ source _ (by
    have wi := i.isLt
    have bj := j.isLt
    change 8 * i.val + j.val < 8 * size
    omega)

end Crypto.BlsG1Neg

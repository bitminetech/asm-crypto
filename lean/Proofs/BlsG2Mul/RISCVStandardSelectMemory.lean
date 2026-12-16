import Proofs.BlsG2Mul.RISCVStandardSelectLoop
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def chosenWord (s : CPU) (bit : Bool) (i : Nat) :=
  s.mem.read64 ((if bit then s.reg 29#5 else s.reg 28#5) + BitVec.ofNat 64 (8 * i))

private theorem destination_fresh (s : CPU) (bit : Bool) (n : Nat) (fit : n < 36) :
    (writeWords s.mem (s.reg 28#5) (chosenWord s bit) n).read64
      (s.reg 28#5 + BitVec.ofNat 64 (8 * n)) =
    s.mem.read64 (s.reg 28#5 + BitVec.ofNat 64 (8 * n)) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, address_delta,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

private theorem source_fresh (s : CPU) (bit : Bool) (n : Nat) (fit : n < 36)
    (separated : ∀ i < 36, ∀ j < 8,
      288 ≤ ((s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) - s.reg 28#5).toNat) :
    (writeWords s.mem (s.reg 28#5) (chosenWord s bit) n).read64
      (s.reg 29#5 + BitVec.ofNat 64 (8 * n)) =
    s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * n)) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have far := separated n fit j.val j.isLt
  omega

theorem prefix_memory (s : CPU) (bit : Bool) (count : s.reg 30#5 = 36#64)
    (mask : s.reg 5#5 = if bit then -1#64 else 0#64)
    (separated : ∀ i < 36, ∀ j < 8,
      288 ≤ ((s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) - s.reg 28#5).toNat)
    (n : Nat) (bound : n ≤ 36) :
    (selectPrefix s n).mem = writeWords s.mem (s.reg 28#5) (chosenWord s bit) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := selectPrefix s n
    have fit : n < 36 := by omega
    have p := prefix_registers s count n (by omega)
    have mem := ih (by omega)
    have selected := select_round_memory mid bit (p.mask.trans mask)
    change (execute selectRound mid).mem = _
    rw [selected, p.dest, p.source, mem]
    change (writeWords _ _ _ n).write64 _ _ = _
    have fresh : (writeWords s.mem (s.reg 28#5) (chosenWord s bit) n).read64
        (if bit then s.reg 29#5 + BitVec.ofNat 64 (8 * n) else s.reg 28#5 + BitVec.ofNat 64 (8 * n)) =
        chosenWord s bit n := by
      cases bit
      · simpa [chosenWord] using destination_fresh s false n fit
      · simpa [chosenWord] using source_fresh s true n fit separated
    rw [fresh]
    rfl

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def dstRegion (s : CPU) : Region := ⟨s.reg 28#5, 288⟩
def srcRegion (s : CPU) : Region := ⟨s.reg 29#5, 288⟩

theorem separation_of_disjoint (s : CPU) (dstValid : (dstRegion s).Valid)
    (srcValid : (srcRegion s).Valid) (apart : (dstRegion s).Disjoint (srcRegion s)) :
    ∀ i < 36, ∀ j < 8,
      288 ≤ ((s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) - s.reg 28#5).toNat := by
  intro i hi j hj
  have src : (srcRegion s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) := by
    apply caller_region_contains_offset _ srcValid
    change 8 * i + j < 288
    omega
  have away : ¬(dstRegion s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) :=
    fun hit => apart _ ⟨hit, src⟩
  exact caller_outside_delta _ dstValid _ away

theorem prefix_memory_disjoint (s : CPU) (bit : Bool) (count : s.reg 30#5 = 36#64)
    (mask : s.reg 5#5 = if bit then -1#64 else 0#64)
    (dstValid : (dstRegion s).Valid) (srcValid : (srcRegion s).Valid)
    (apart : (dstRegion s).Disjoint (srcRegion s)) (n : Nat) (bound : n ≤ 36) :
    (selectPrefix s n).mem = writeWords s.mem (s.reg 28#5) (chosenWord s bit) n :=
  prefix_memory s bit count mask (separation_of_disjoint s dstValid srcValid apart) n bound

#print axioms prefix_memory_disjoint
#print axioms prefix_memory
end Crypto.BlsG2Mul.Standard.RISCV64

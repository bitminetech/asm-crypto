import Proofs.BlsG2Mul.RISCVStandardCopyLoop
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (address_delta caller_region_contains_offset caller_outside_delta)
open Crypto.Baseline (Region)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def copyDest (s : CPU) : Region := ⟨s.reg 30#5, 288⟩
def copySource (s : CPU) : Region := ⟨s.reg 29#5, 288⟩
def copyWord (s : CPU) (i : Nat) := s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * i))

theorem copy_separation (s : CPU) (dv : (copyDest s).Valid)
    (sv : (copySource s).Valid) (apart : (copyDest s).Disjoint (copySource s)) :
    ∀ i < 36, ∀ j < 8, 288 ≤ ((s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) - s.reg 30#5).toNat := by
  intro i hi j hj
  have src : (copySource s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) := by
    apply caller_region_contains_offset _ sv
    change 8 * i + j < 288
    omega
  have away : ¬(copyDest s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) :=
    fun hit => apart _ ⟨hit, src⟩
  exact caller_outside_delta _ dv _ away

theorem copy_prefix_memory (s : CPU) (count : s.reg 7#5 = 36#64)
    (dv : (copyDest s).Valid) (sv : (copySource s).Valid)
    (apart : (copyDest s).Disjoint (copySource s)) (n : Nat) (bound : n ≤ 36) :
    (copyPrefix s n).mem = writeWords s.mem (s.reg 30#5) (copyWord s) n := by
  have separated := copy_separation s dv sv apart
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := copyPrefix s n
    have fit : n < 36 := by omega
    have p := copy_prefix_registers s count n (by omega)
    have mem := ih (by omega)
    change (execute roundCopy mid).mem = _
    rw [copy_memory, p.dest, p.source, mem]
    change (writeWords _ _ _ n).write64 _ _ = _
    have fresh : (writeWords s.mem (s.reg 30#5) (copyWord s) n).read64
        (s.reg 29#5 + BitVec.ofNat 64 (8 * n)) = copyWord s n := by
      unfold copyWord
      apply read64_eq_of_cells
      intro j
      apply writeWords_outside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have far := separated n fit j.val j.isLt
      omega
    rw [fresh]
    rfl

theorem copy_word (s : CPU) (count : s.reg 7#5 = 36#64)
    (dv : (copyDest s).Valid) (sv : (copySource s).Valid)
    (apart : (copyDest s).Disjoint (copySource s)) (i : Fin 36) :
    (copyPrefix s 36).mem.read64 (s.reg 30#5 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * i.val)) := by
  rw [copy_prefix_memory s count dv sv apart 36 (by decide)]
  exact writeWords_word s.mem _ (copyWord s) 36 i.val i.isLt (by decide)

#print axioms copy_prefix_memory
#print axioms copy_word
end Crypto.BlsG2Mul.Standard.RISCV64

import Proofs.BlsSkToPk.RISCVCopyLoop
import Proofs.BlsG1Mul.RISCVStandardCopyMemory

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (address_delta caller_region_contains_offset caller_outside_delta)
open Crypto.Baseline (Region)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def targetBlock (xy : Bool) (s : CPU) : Region := ⟨s.reg 30#5, 8 * limbs xy⟩
def sourceBlock (xy : Bool) (s : CPU) : Region := ⟨s.reg 29#5, 8 * limbs xy⟩
theorem block_separation (xy : Bool) (s : CPU) (dv : (targetBlock xy s).Valid)
    (sv : (sourceBlock xy s).Valid) (apart : (targetBlock xy s).Disjoint (sourceBlock xy s)) :
    ∀ i < limbs xy, ∀ j < 8, 8 * limbs xy ≤ ((s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) - s.reg 30#5).toNat := by
  intro i hi j hj
  have src : (sourceBlock xy s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) := by
    apply caller_region_contains_offset _ sv
    change 8 * i + j < 8 * limbs xy
    omega
  have away : ¬(targetBlock xy s).Contains (s.reg 29#5 + BitVec.ofNat 64 (8 * i + j)) :=
    fun hit => apart _ ⟨hit, src⟩
  exact caller_outside_delta _ dv _ away

theorem copy_prefix_memory (xy : Bool) (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 (limbs xy))
    (dv : (targetBlock xy s).Valid) (sv : (sourceBlock xy s).Valid)
    (apart : (targetBlock xy s).Disjoint (sourceBlock xy s)) (n : Nat) (bound : n ≤ limbs xy) :
    (copyPrefix s n).mem = writeWords s.mem (s.reg 30#5) (copyWord s) n := by
  have separated := block_separation xy s dv sv apart
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := copyPrefix s n
    have fit : n < limbs xy := by omega
    have p := copy_prefix_registers xy s count n (by omega)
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

theorem block_word (xy : Bool) (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 (limbs xy))
    (dv : (targetBlock xy s).Valid) (sv : (sourceBlock xy s).Valid)
    (apart : (targetBlock xy s).Disjoint (sourceBlock xy s)) (i : Fin (limbs xy)) :
    (copyPrefix s (limbs xy)).mem.read64 (s.reg 30#5 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * i.val)) := by
  rw [copy_prefix_memory xy s count dv sv apart (limbs xy) le_rfl]
  exact writeWords_word s.mem _ (copyWord s) (limbs xy) i.val i.isLt (by cases xy <;> decide)

#print axioms copy_prefix_memory
#print axioms block_word
end Crypto.BlsSkToPk.RISCV64

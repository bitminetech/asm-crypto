import Proofs.BlsMillerDouble.ARMBounds
import Proofs.BlsMillerDouble.ARMTest
import Proofs.BlsMillerDouble.ARMCopy

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Layout MemoryGrants word_reads word_writes)
open Crypto.BlsG2Double.ARM64 (ZeroReads)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {s : Arm64.State} {own : Nat}

theorem zero_reads (g : MemoryGrants l own s.mem) (p : Pointers l s) : ZeroReads s := by
  have fit : l.fits .z := by change 192 + 96 ≤ 288; decide
  intro i
  rw [p.point]
  exact word_reads (Layout.slot_valid g.space.valid fit) (g.read_slot fit (by decide))
    (by change 8 * 12 ≤ 96; decide) i

theorem finite_finish (g : MemoryGrants l own s.mem) (p : Pointers l s) (dbl : l.addition = false) :
    let t := runDecoded copyZ s
    Finish l false s.mem t.mem ∧ t.pc = s.pc + 56#64 ∧ t.sp = s.sp ∧ t.status = s.status := by
  have fit : l.fits .w7 := by
    change 672 + 96 ≤ if l.addition then 672 else 768
    rw [dbl]
    decide
  have dst : l.fits .z := by change 192 + 96 ≤ 288; decide
  apply copy_effect_z g.space.valid dbl p
  · rw [show l.work + 672#64 = (l.slot .w7).base from rfl]
    exact word_reads (m := s.mem) (n := 12) (Layout.slot_valid g.space.valid fit)
      (g.read_slot fit (by decide)) (by change 96 ≤ 96; decide)
  · rw [show l.t + 192#64 = (l.slot .z).base from rfl]
    exact word_writes (m := s.mem) (n := 12) (Layout.slot_valid g.space.valid dst)
      (g.write_slot dst (by decide)) (by change 96 ≤ 96; decide)

#print axioms zero_reads
#print axioms finite_finish

end Crypto.BlsMillerDouble.ARM64

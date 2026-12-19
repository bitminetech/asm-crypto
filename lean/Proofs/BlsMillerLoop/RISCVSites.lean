import Proofs.BlsMillerLoop.RISCVCopyReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

def copySite (sq : Bool) : Nat := if sq then 216 else 292
def copyEnd (sq : Bool) : Nat := if sq then 242 else 320

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle ReadWindow WriteWindow execute loop)

theorem copy_checks (sq : Bool) :
    checkFragment (copySite sq) (setCopy sq) = true ∧
    checkFragment (copySite sq + (if sq then 8 else 10)) copyCycle = true := by
  cases sq <;> decide +kernel

theorem transfer {start s : CPU} {b : Buffers} (sq : Bool) (v : b.Valid) (a : Pointers b s)
    (placed : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 (copySite sq))
    (reads : ReadWindow (copiedRegion (b.src sq) 72) s.mem) (writes : WriteWindow b.output s.mem) :
    let t := loop copyCycle 72 (execute (setCopy sq) s)
    LinkedReplay start.pc s (transferTrace s sq) t ∧ CopyBack b (b.src sq) s.mem t.mem ∧
      Carried s t ∧ t.reg 2 = s.reg 2 ∧ t.pc = start.pc + BitVec.ofNat 64 (copyEnd sq) := by
  obtain ⟨p,q⟩ := copy_checks sq
  have path := transfer_replay sq v a placed pc p q reads writes
  obtain ⟨effect,regs,sp,next⟩ := copied a v sq
  refine ⟨path,effect,regs,sp,?_⟩
  rw [next,pc,BitVec.add_assoc]
  cases sq <;> rfl

#print axioms copy_checks
#print axioms transfer

end Crypto.BlsMillerLoop.RISCV64

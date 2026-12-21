import Proofs.KzgVerifyCellKzgProofBatch.RISCVWaiting

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.RISCV64 (reportShort report cellJump leave jump_effect)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (execute observations Op)
open Crypto.BlsXmd.RISCV64 (li ins lift)

def mark (small : Bool) (s : CPU) := execute (code (failure small)) s
def reportLog (small : Bool) (s : CPU) := observations (code (failure small)) s

variable {c : Context} {s t : CPU} {small : Bool}

theorem reported (pc : t.pc = c.base + BitVec.ofNat 64 (offset (failure small))) :
    let u := mark small t
    u.pc = c.base + 1336#64 ∧ u.reg 2 = t.reg 2 ∧ u.mem = t.mem := by
  cases small
  · change t.pc = c.base + 1370#64 at pc
    obtain ⟨_,pos,sp,mem⟩ := CountChecks.restore_effect t
    refine ⟨?_,sp,mem⟩
    change (CountChecks.restore t).pc = _
    rw [pos,pc]
    bv_omega
  · change t.pc = c.base + 1366#64 at pc
    simp (config := {decide := true}) [mark,failure,code,reportShort,cellJump,
      execute,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,
      pc,BitVec.add_assoc]

theorem reportSame (small : Bool) (pc : s.pc = t.pc) :
    reportLog small s = reportLog small t := by
  cases small <;> exact congrArg (fun p => [[Access.fetch p 2],[Access.fetch (p + 2) 2]]) pc

#print axioms reported
#print axioms reportSame
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

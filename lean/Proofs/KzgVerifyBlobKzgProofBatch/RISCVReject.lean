import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReplay
import Proofs.KzgVerifyBlobKzgProofBatch.Failure
import Proofs.KzgBatchImages.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 42000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
abbrev lower := Crypto.AES128CTR.RISCV64.Op.core

def test (k : Check) := [br .ne 10 0 (rvFailure k).delta]
def report : Check → List Op
  | .parse => []
  | .commitment => [li 10 13]
  | .proof => [li 10 14]

def exitOps (k : Check) := report k ++ leave .blob

theorem checked (k : Check) :
    checkFragment (rvFailure k).pc ((test k).map lower) = true ∧
    checkFragment (rvFailure k).fail ((exitOps k).map lower) = true := by
  cases k <;> decide +kernel

theorem gate (k : Check) (s : CPU) :
    execute (test k) s = {s with pc := s.pc + (if s.reg 10 = 0 then 4#64 else (rvFailure k).delta)} := by
  by_cases h : s.regs[10] = 0#64
  all_goals simp (config := {decide := true}) [execute,test,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,h]

theorem gate_log (k : Check) (s : CPU) :
    observations ((test k).map lower) s = [[.fetch s.pc 4]] := rfl

theorem reported (k : Check) (s : CPU) (raw : s.reg 10 = k.raw) :
    let u := execute (report k) s
    u.reg 10 = k.code ∧ u.mem = s.mem ∧ u.reg 2 = s.reg 2 := by
  cases k
  case parse => exact ⟨raw,rfl,rfl⟩
  all_goals simp (config := {decide := true}) [report,li,ins,lift,execute,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.put,CPU.reg,Check.code]

def out (k : Check) (s : CPU) := execute (exitOps k) (execute (test k) s)
def log (k : Check) (s : CPU) := observations ((test k).map lower) s ++
  observations ((exitOps k).map lower) (execute (test k) s)

theorem rejected {k : Check} {v : Input} {i : Nat} {a : Batch} (fail : Failed v i a k)
    (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 (rvFailure k).pc)
    (code : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (raw : s.reg 10 = k.raw)
    (grants : DataGrants ((exitOps k).map lower) (execute (test k) s)) :
    let t := out k s
    Replay base s (log k s) t ∧ reference v = (t.reg 10,none) ∧
    t.reg 2 = s.reg 2 + 160#64 ∧ t.pc = s.mem.read64 (s.reg 2 + 48#64) &&& ~~~(1#64) ∧
    t.mem = s.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
      s.mem.read64 (frameSlotAddress 48 s slot) := by
  let u := execute (test k) s
  let w := execute (report k) u
  have atExit : u.pc = base + BitVec.ofNat 64 (rvFailure k).fail := by
    unfold u
    rw [gate,raw,if_neg k.nonzero.1]
    simp only [pc,BitVec.add_assoc]
    cases k <;> rfl
  have first : Replay base s (observations ((test k).map lower) s) u :=
    fragment_replay (checked k).1 pc code entry (by exact ⟨rfl,trivial⟩)
  have last : Replay base u (observations ((exitOps k).map lower) u) (out k s) := by
    have path := fragment_replay (checked k).2 atExit (by unfold u; rw [gate]; exact ⟨code.bytes,code.readOnly⟩)
      (by unfold u; rw [gate]; exact ⟨entry.align,entry.executable⟩) grants
    cases k <;> exact path
  obtain ⟨value,mem,sp⟩ := reported k u (by unfold u; rw [gate]; exact raw)
  have same : w.mem = s.mem := mem.trans (by unfold u; rw [gate])
  have stack : w.reg 2 = s.reg 2 := sp.trans (by unfold u; rw [gate]; rfl)
  have endRun := leave_effect .blob w
  have eq : out k s = execute (leave .blob) w := by
    unfold out exitOps
    rw [execute_append]
  dsimp only
  refine ⟨first.append last,?_⟩
  change (execute (leave .blob) w).reg 10 = w.reg 10 ∧ _ at endRun
  rw [eq,endRun.1,show w.reg 10 = k.code from value]
  have post := endRun.2
  simp only [frameSlotAddress,same,stack,show w.reg 2#5 = s.reg 2#5 from stack] at post
  exact ⟨fail.answer,post⟩

#print axioms checked
#print axioms gate
#print axioms gate_log
#print axioms reported
#print axioms rejected
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject

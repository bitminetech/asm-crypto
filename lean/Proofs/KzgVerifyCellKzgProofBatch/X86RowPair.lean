import Proofs.KzgVerifyCellKzgProofBatch.X86RowLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open Blocks (Context)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (observes)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step)

private theorem args_events (r : Rows) (s : Cpu) (live : s.ms = none) :
    Native.eventsFor (args r) s = record s.rip (args r)
      (match r with
        | .commitments => [[],[],[rd (s.regs.get .rsp + 88#64)],[rd (s.regs.get .rsp + 16#64)]]
        | .cells => [[],[rd (s.regs.get .rsp + 32#64)],[],[],[]]
        | .proofs => [[],[],[],[rd (s.regs.get .rsp + 24#64)]]) := by
  cases r <;> simp only [args,Native.eventsFor,record]
  case' commitments =>
    rw [step_imulr _ _ _ _ live rfl rfl,add_step _ .rdi _ _ (by exact live) rfl,
      step_imulr _ _ _ _ (by exact live) rfl rfl]
  case' cells =>
    rw [step_shift_reg_nonzero _ _ _ _ live (by decide),load_word_effect _ _ _ _ _ (by exact live),
      add_step _ _ _ _ (by exact live) rfl,step_lea _ .rdi _ (by exact live) rfl]
  case' proofs =>
    rw [step_imulr _ _ _ _ live rfl rfl,add_step _ .rdi _ _ (by exact live) rfl,
      step_imulr _ _ _ _ (by exact live) rfl rfl]
  all_goals
    simp (config := {decide := true}) [Native.data,Native.operand,
      Native.slot,observes,localAccesses,operandAccess,dataAccesses,rd,Regs.get_set_ne,loadWord,
      fromReg,Ea.addr,Ea.offset,Size.bytes,BitVec.add_assoc]

variable {c : Context} {r : Rows} {s t : Cpu}

theorem Body.paired (h : Body c r s) (g : Body c r t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (launched c r s) ∧ Path c t log (launched c r t) ∧
      log.length = (args r).length + 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq : launchLog c r s = launchLog c r t := by
    rw [launchLog,launchLog,args_events _ _ h.live,args_events _ _ g.live,
      Calls.callPush,Calls.callPush,h.pcAtCall,g.pcAtCall,h.stack,g.stack,pc,sp]
  refine ⟨_,h.run,eq.symm ▸ g.run,?_⟩
  cases r <;> rfl

#print axioms Body.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

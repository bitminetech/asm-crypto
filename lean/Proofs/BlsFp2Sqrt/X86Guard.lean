import Proofs.BlsFp2Sqrt.X86Reference
import Proofs.BlsFp2Sqrt.X86RootMany

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

def guardJump : Instr := ⟨.jcc .e 204#64, 6⟩
def guardPacket : List Instr := [testResult .r12, guardJump]

theorem test_result (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (testResult r) s = { s with
      flags := Flags.logic .b (Value.trunc .b (s.regs.get r)) s.oracle.draw.1 s.flags
      oracle := s.oracle.draw.2
      rip := s.rip+3#64 } := by
  simp [testResult, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit]

theorem plain_test (r : GPR) : Plain (testResult r) := by
  intro s active
  exact ⟨rfl, by rw [test_result s r active]; exact active, by rw [test_result s r active]; rfl⟩

structure Guarded {base : Val} (c : Invocation base) (s out : Cpu) : Prop where
  pc : out.rip = if accepted c.cpu then base+488#64 else base+692#64
  live : out.ms = none
  ctx : Context c out
  mem : out.mem = s.mem
  regs : out.regs = s.regs

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem guard_stage {base : Val} {c : Invocation base} {s : Cpu} (before : RootComputed c s) :
    let out := execute guardPacket s
    LinkedReplay (family base) c.authority s (setupTrace (base+479#64) guardPacket) out ∧ Guarded c s out := by
  let mid := step (testResult .r12) s
  let out := step guardJump mid
  change LinkedReplay (family base) c.authority s (setupTrace (base+479#64) guardPacket) out ∧ Guarded c s out
  have test := test_result s .r12 before.live
  have p : mid.rip = base+482#64 := by
    change mid = _ at test
    rw [test,before.pc,BitVec.add_assoc]
    rfl
  have live : mid.ms = none := (congrArg Cpu.ms test).trans before.live
  have jumped : mid.rip+6#64+204#64 = base+692#64 := by rw [p]; simp only [BitVec.add_assoc]; rfl
  have advanced : mid.rip+6#64 = base+488#64 := by rw [p,BitVec.add_assoc]; rfl
  have right := permitted_step c (show mid.rip = base+BitVec.ofNat 64 482 from p) live (i := guardJump)
    (data := []) rfl (by simp) (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)
    (show AllowedPacket base c.authority 488 [] out [] out from ⟨rfl,rfl⟩)
  have path := permitted_step c (show s.rip = base+BitVec.ofNat 64 479 from before.pc) before.live
    (i := testResult .r12) (data := []) rfl (by simp) (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) right
  rw [before.pc,p] at path
  have actual : LinkedReplay (family base) c.authority s (setupTrace (base+479#64) guardPacket) out :=
    wrapper_run c (show CodePacket 479 guardPacket from flag_code.2.2.1)
      (loaded_wrapper_view (before.context.loaded .wrapper)) (by
        have trace : setupTrace (base+479#64) guardPacket =
            [(base+479#64,testResult .r12,[]),(base+482#64,guardJump,[])] := by
          change [(base+479#64,testResult .r12,[]),(base+479#64+3#64,guardJump,[])] = _
          rw [BitVec.add_assoc]
          rfl
        rw [trace]; exact path)
  have branch := step_jcc (s := mid) (len := 6) .e 204#64 live (fun _ => by
    rw [jumped]
    exact ((wrapper_rights c).code 692 (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)).1)
  have flag : mid.flags.zf = (normTag c.cpu == 0#64) := by
    rw [show mid.flags.zf = _ from test_flag s .r12 before.live,before.tag]
  have taken : out = if normTag c.cpu == 0#64 then {mid with rip := base+692#64}
      else {mid with rip := base+488#64} := by
    change out = _ at branch
    rw [branch]
    change mid.setRip (if Cc.e.eval mid.flags then _ else _) = _
    rw [show Cc.e.eval mid.flags = mid.flags.zf from rfl,flag]
    split
    · rw [jumped]; rfl
    · rw [advanced]; rfl
  have nextPC : out.rip = if accepted c.cpu then base+488#64 else base+692#64 := by
    rw [taken,accepted_tag]
    rcases norm_tag_binary c.cpu with one|zero
    · simp [one]
    · simp [zero]
  have sameMemory : mid.mem = s.mem := by change (step (testResult .r12) s).mem = _; rw [test]
  have sameRegs : mid.regs = s.regs := by change (step (testResult .r12) s).regs = _; rw [test]
  refine ⟨actual, nextPC, ?_, before.context.advance actual, ?_, ?_⟩
  all_goals rw [taken]; split <;> assumption

end Crypto.BlsFp2Sqrt.X86_64

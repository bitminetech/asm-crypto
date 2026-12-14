import Proofs.BlsFp2Sqrt.X86Forms
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64
  (callerEnter caller_enter_execution enteredCaller entered_caller_state callerStack execute_append)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFp2Neg.X86_64 (move move_effect)

def exponentLea : Instr :=
  ⟨.lea .q .r14 { ripRel := true, disp := BitVec.ofInt 64 (x86ExponentDelta - 30) }, 7⟩

def capture : List Instr :=
  callerEnter 200#64 7 ++ [move .rbx .rsi, move .rbp .rdi, exponentLea]

set_option maxRecDepth 18000 in
theorem capture_code : code.take capture.length = capture := by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel

structure Captured (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = s.rip + 30#64
  stack : t.regs.get .rsp = (workArea s).base
  memory : t.mem = pushedMemory s 6
  output : t.regs.get .rbx = s.regs.get .rsi
  input : t.regs.get .rbp = s.regs.get .rdi
  exponent : t.regs.get .r14 = (exponentArea s.rip).base

private theorem literal_effect (s : Cpu) (live : s.ms = none) :
    step exponentLea s =
      { s with
        regs := s.regs.set .r14 (s.rip + 7#64 + BitVec.ofInt 64 (x86ExponentDelta - 30))
        rip := s.rip + 7#64 } := by
  simp [exponentLea, step, Cpu.stopped, live, Op.lockIllegal, Ea.addr, Ea.offset,
    Cpu.setReg, Cpu.setRip, Value.writeView_q]

set_option maxRecDepth 18000 in
theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  let saved := enteredCaller s 200#64 7
  obtain ⟨running, pc, regs, memory⟩ := entered_caller_state s 200#64 7
  change saved.ms = s.ms at running
  change saved.rip = s.rip + (10#64 + 7#64) at pc
  change saved.regs = s.regs.set .rsp (callerStack s 200#64) at regs
  change saved.mem = pushedMemory s 6 at memory
  have alive := running.trans live
  unfold capture
  rw [execute_append, caller_enter_execution _ _ _ live]
  change Captured s (execute [move .rbx .rsi, move .rbp .rdi, exponentLea] saved)
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ _ _ alive, move_effect _ _ _ (by exact alive), literal_effect _ (by exact alive)]
  constructor <;>
    simp (config := {decide := true}) [alive, pc, regs, memory, Regs.get_set_ne,
      callerStack, BitVec.sub_sub, BitVec.add_assoc, work_address, exponentArea]
  all_goals rfl

end Crypto.BlsFp2Sqrt.X86_64

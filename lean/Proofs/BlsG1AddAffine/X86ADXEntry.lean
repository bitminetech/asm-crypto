import Proofs.BlsG1AddAffine.X86ADXCode
import Proofs.BlsFp2Neg.X86Entry
import Proofs.BlsG1AddAffine.MemoryPlan

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution enteredCaller entered_caller_state)
open Crypto.KzgBitReversal.X86_64 (move)

def operandAddress (s : Cpu) : Operand → Val
  | .first i => s.regs.get .rbp + BitVec.ofNat 64 (48*i.val)
  | .second i => s.regs.get .r12 + BitVec.ofNat 64 (48*i.val)
  | .temporary i => s.regs.get .rsp + BitVec.ofNat 64 (48*i.val)

def argumentBytes (stage : Stage) : Nat := ((arguments stage).map Instr.len).sum

def prepared (stage : Stage) (s : Cpu) := execute (arguments stage) s

structure Arguments (stage : Stage) (s t : Cpu) : Prop where
  out : t.regs.get .rdx = operandAddress s (.temporary stage.output)
  left : t.regs.get .rdi = operandAddress s stage.left
  right : t.regs.get .rsi = operandAddress s stage.right
  firstPointer : t.regs.get .rbp = s.regs.get .rbp
  secondPointer : t.regs.get .r12 = s.regs.get .r12
  resultPointer : t.regs.get .rbx = s.regs.get .rbx
  workspace : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (argumentBytes stage)
  live : t.ms = none

theorem argument_effect (stage : Stage) (s : Cpu) (live : s.ms = none) :
    Arguments stage s (prepared stage s) := by
  rcases stage with ⟨op, out, a, b⟩
  cases a <;> cases b <;> constructor <;>
    simp (config := {decide := true}) [argumentBytes, prepared, arguments, operandAddress, address, execute,
      lea_reg, Regs.get_set_ne, Regs.get_set_same, live, BitVec.ofNat_add, BitVec.add_assoc]
  all_goals rw [← BitVec.add_assoc 4#64]; rfl

def callee (base : Val) (stage : Stage) := base + BitVec.ofInt 64 (delta stage.operation)
def resume (base : Val) (offset : Nat) := base + BitVec.ofNat 64 (offset+5)

def entered (base : Val) (stage : Stage) (offset : Nat) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp-8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp-8#64) (resume base offset)
    rip := callee base stage}

theorem call_effect (base : Val) (stage : Stage) (offset : Nat) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 offset)
    (live : s.ms = none) (receiver : canonical (callee base stage) = true) :
    step (call stage offset) s = entered base stage offset s := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (delta stage.operation - offset - 5) = callee base stage := by
    rw [pc, callee, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_natCast]
    rw [show 5#64 = BitVec.ofInt 64 5 from rfl]
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 2
    omega
  have back : s.rip + 5#64 = resume base offset := by
    rw [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have safe : canonical (s.rip + 5#64 + BitVec.ofInt 64 (delta stage.operation-offset-5)) = true :=
    address ▸ receiver
  rw [call, linkedCall, step_call_rel _ live safe, entered, address, back]
  rfl

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rdx, s.regs.get .rsp-680#64,
    ⟨s.regs.get .rsp-744#64, 64⟩⟩

structure Pointers (l : Layout) (s : Cpu) : Prop where
  first : s.regs.get .rbp = l.first
  second : s.regs.get .r12 = l.second
  destination : s.regs.get .rbx = l.destination
  workspace : s.regs.get .rsp = l.work

structure Captured (s t : Cpu) : Prop where
  pointers : Pointers (layout s) t
  memory : t.mem = Crypto.HMACSHA256.X86_64.pushedMemory s 6
  live : t.ms = s.ms
  pc : t.rip = s.rip+26#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture, Crypto.Poly1305.X86_64.execute_append, caller_enter_execution _ _ _ live]
  let entered := enteredCaller s 632#64 7
  obtain ⟨running, enteredPc, regs, mem⟩ := entered_caller_state s 632#64 7
  have ready : entered.ms = none := running.trans live
  have asPoly (d r : GPR) : move d r = Crypto.Poly1305.X86_64.move d r := rfl
  simp (config := {decide := true}) [asPoly, execute, Crypto.Poly1305.X86_64.move_effect, ready, live,
    running, enteredPc, regs, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, mem, live.symm, ?_⟩ <;>
    simp (config := {decide := true}) [layout, regs, enteredPc, Regs.get_set_ne, Regs.get_set_same,
      Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub, BitVec.add_assoc]

end Crypto.BlsG1AddAffine.X86_64.ADX

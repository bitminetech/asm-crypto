import Proofs.BlsG2Double.X86Code
import Proofs.BlsFp2Neg.X86Entry
import Proofs.BlsG2Double.MemoryPlan

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution enteredCaller entered_caller_state)
open Crypto.KzgBitReversal.X86_64 (move)

def operandAddress (s : Cpu) : BlsG2Double.Operand → Val
  | .input i => s.regs.get .rbp + BitVec.ofNat 64 (96 * i.val)
  | .temporary i => s.regs.get .rsp + BitVec.ofNat 64 (96 * i.val)

def argumentBytes (stage : Stage) : Nat := ((arguments stage).map Instr.len).sum

def prepared (stage : Stage) (s : Cpu) := execute (arguments stage) s

structure Arguments (stage : Stage) (s t : Cpu) : Prop where
  out : t.regs.get (if callee stage = .square then .rsi else .rdx) = operandAddress s (.temporary stage.output)
  left : t.regs.get .rdi = operandAddress s stage.left
  right : callee stage ≠ .square → t.regs.get .rsi = operandAddress s stage.right
  resultPointer : t.regs.get .rbx = s.regs.get .rbx
  inputPointer : t.regs.get .rbp = s.regs.get .rbp
  workspace : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (argumentBytes stage)
  live : t.ms = none

theorem argument_effect (stage : Stage) (s : Cpu) (live : s.ms = none) :
    Arguments stage s (prepared stage s) := by
  rcases stage with ⟨op, out, a, b⟩
  by_cases unary : callee ⟨op, out, a, b⟩ = .square <;>
    cases a <;> cases b <;> constructor <;>
    simp (config := {decide := true}) [argumentBytes, prepared, arguments, operandAddress, address, execute,
      lea_reg, Regs.get_set_ne, Regs.get_set_same, live, unary, BitVec.ofNat_add, BitVec.add_assoc]

def calleeAddress (base : Val) (stage : Stage) := base + BitVec.ofInt 64 (Callee.delta hasADX (callee stage))
def resume (base : Val) (offset : Nat) := base + BitVec.ofNat 64 (offset+5)

def entered (base : Val) (stage : Stage) (offset : Nat) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp-8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp-8#64) (resume base offset)
    rip := calleeAddress base stage}

theorem call_effect (base : Val) (stage : Stage) (offset : Nat) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 offset)
    (live : s.ms = none) (receiver : canonical (calleeAddress base stage) = true) :
    step (call stage offset hasADX) s = entered base stage offset s := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (Callee.delta hasADX (callee stage) - offset - 5) = calleeAddress base stage := by
    rw [pc, calleeAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_natCast]
    rw [show 5#64 = BitVec.ofInt 64 5 from rfl]
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 2
    omega
  have back : s.rip + 5#64 = resume base offset := by
    rw [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have safe : canonical (s.rip + 5#64 + BitVec.ofInt 64 (Callee.delta hasADX (callee stage)-offset-5)) = true :=
    address ▸ receiver
  rw [call, step_call_rel _ live safe, entered, address, back]
  rfl

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rsp-536#64, ⟨s.regs.get .rsp-856#64, 320⟩⟩

structure Pointers (l : Layout) (s : Cpu) : Prop where
  source : s.regs.get .rbp = l.source
  destination : s.regs.get .rbx = l.destination
  workspace : s.regs.get .rsp = l.work

structure Captured (s t : Cpu) : Prop where
  pointers : Pointers (layout s) t
  memory : t.mem = Crypto.HMACSHA256.X86_64.pushedMemory s 6
  live : t.ms = s.ms
  pc : t.rip = s.rip+23#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture, Crypto.Poly1305.X86_64.execute_append, caller_enter_execution _ _ _ live]
  let entered := enteredCaller s 488#64 7
  obtain ⟨running, enteredPc, regs, mem⟩ := entered_caller_state s 488#64 7
  have ready : entered.ms = none := running.trans live
  have asPoly (d r : GPR) : move d r = Crypto.Poly1305.X86_64.move d r := rfl
  simp (config := {decide := true}) [asPoly, execute, Crypto.Poly1305.X86_64.move_effect, ready, live,
    running, enteredPc, regs, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  refine ⟨⟨?_, ?_, ?_⟩, mem, live.symm, ?_⟩ <;>
    simp (config := {decide := true}) [layout, regs, enteredPc, Regs.get_set_ne, Regs.get_set_same,
      Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub, BitVec.add_assoc]

end Crypto.BlsG2Double.X86_64

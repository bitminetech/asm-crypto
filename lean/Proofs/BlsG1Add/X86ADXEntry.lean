import Proofs.BlsG1Add.X86ADXCode
import Proofs.BlsG1Add.X86Entry
import Proofs.BlsG1Add.StandardMemory

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open X86 Crypto.BlsG1Add
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.X86_64 (operandAddress address linkedCall)

def argumentBytes (stage : Stage) : Nat := ((arguments stage).map Instr.len).sum

def prepared (stage : Stage) (s : Cpu) := execute (arguments stage) s

structure Arguments (stage : Stage) (s t : Cpu) : Prop where
  out : t.regs.get .rdx = operandAddress s (.temporary stage.output)
  left : t.regs.get .rdi = operandAddress s stage.left
  right : t.regs.get .rsi = operandAddress s stage.right
  firstPointer : t.regs.get .rbx = s.regs.get .rbx
  secondPointer : t.regs.get .rbp = s.regs.get .rbp
  resultPointer : t.regs.get .r12 = s.regs.get .r12
  workspace : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (argumentBytes stage)
  live : t.ms = none

theorem argument_effect (stage : Stage) (s : Cpu) (live : s.ms = none) :
    Arguments stage s (prepared stage s) := by
  rcases stage with ⟨op, out, a, b⟩
  cases a <;> cases b <;> constructor <;>
    simp (config := {decide := true}) [argumentBytes, prepared, arguments, operandAddress, address, execute,
      lea_reg, Regs.get_set_ne, Regs.get_set_same, live, BitVec.ofNat_add, BitVec.add_assoc] <;> try bv_omega

def call (stage : Stage) (offset : Nat) : Instr := linkedCall (delta stage.operation) offset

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

end Crypto.BlsG1Add.Standard.X86_64.ADX

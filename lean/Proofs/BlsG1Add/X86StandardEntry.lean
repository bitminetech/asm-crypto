import Proofs.BlsG1Add.X86StandardCode
import Proofs.BlsG1Add.X86Entry
import Proofs.BlsG1Add.StandardMemory

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1Add.Standard.X86_64

open X86 Crypto.BlsG1Add
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.X86_64 (operandAddress address)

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

end Crypto.BlsG1Add.Standard.X86_64

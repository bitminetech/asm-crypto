import Proofs.BlsG1Mul.X86ADXChildPair
import Proofs.BlsG1Mul.X86ADXBlocks
import Proofs.BlsFp2Neg.X86Entry

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def argsDouble : List Instr := [⟨.lea .q .rdi (fromReg .rsp 0#64),4⟩,
  ⟨.lea .q .rsi (fromReg .rsp 288#64),8⟩]
def argsAdd : List Instr := [⟨.lea .q .rdi (fromReg .rsp 288#64),8⟩,
  ⟨.lea .q .rsi (fromReg .rsp 144#64),8⟩,
  ⟨.lea .q .rdx (fromReg .rsp 0#64),4⟩]

theorem argument_images : doubleArgs = argsDouble ∧ addArgs = argsAdd := by decide +kernel

structure DoubleArgs (s t : Cpu) : Prop where
  source : t.regs.get .rdi = s.regs.get .rsp
  destination : t.regs.get .rsi = s.regs.get .rsp + 288#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 12#64
  live : t.ms = none

structure AddArgs (s t : Cpu) : Prop where
  left : t.regs.get .rdi = s.regs.get .rsp + 288#64
  right : t.regs.get .rsi = s.regs.get .rsp + 144#64
  destination : t.regs.get .rdx = s.regs.get .rsp
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 20#64
  live : t.ms = none

theorem double_args_effect (s : Cpu) (live : s.ms = none) : DoubleArgs s (execute doubleArgs s) := by
  rw [argument_images.1]
  constructor <;> simp (config := {decide := true}) [argsDouble,execute,lea_reg,Regs.get_set_ne,
    Regs.get_set_same,live,BitVec.add_assoc]

theorem add_args_effect (s : Cpu) (live : s.ms = none) : AddArgs s (execute addArgs s) := by
  rw [argument_images.2]
  constructor <;> simp (config := {decide := true}) [argsAdd,execute,lea_reg,Regs.get_set_ne,
    Regs.get_set_same,live,BitVec.add_assoc]

#print axioms argument_images
#print axioms double_args_effect
#print axioms add_args_effect
end Crypto.BlsG1Mul.Standard.X86_64.ADX

import Proofs.BlsG1InSubgroup.X86WrapperFrame

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.BlsG1InSubgroup.Image (x86ScalarDelta x86ADXScalarDelta)

set_option maxRecDepth 16000

private def stackArg (dst : GPR) : Instr := ⟨.lea .q dst (fromReg .rsp 144#64),8⟩

private def tableArg (disp : Val) : Instr := ⟨.lea .q .rsi {ripRel := true, disp := disp},7⟩

def scalarArgs (again : Bool) : List Instr :=
  if again then [stackArg .rdi, tableArg 64804#64, move .rdx .rsp]
  else [move .rdi .rbx, tableArg 64832#64, stackArg .rdx]

def scalarSetupOffset (again : Bool) : Nat := if again then 101 else 78

def scalarCallOffset (again : Bool) : Nat := if again then 119 else 96

theorem scalar_arguments_decode (adx again : Bool) :
    (if again then [101,109,116] else [78,81,88]).map (wrapperAt adx) =
      (scalarArgs again).map some := by
  cases adx <;> cases again <;> decide +kernel

private theorem stack_step (s : Cpu) (dst : GPR) (live : s.ms = none) :
    step (stackArg dst) s =
      {s with regs := s.regs.set dst (s.regs.get .rsp + 144#64), rip := s.rip + 8#64} := by
  simp [stackArg, step, live, Cpu.stopped, fromReg, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, BitVec.add_comm]

private theorem table_step (s : Cpu) (disp : Val) (live : s.ms = none) :
    step (tableArg disp) s =
      {s with regs := s.regs.set .rsi (s.rip + 7#64 + disp), rip := s.rip + 7#64} := by
  simp [tableArg, step, live, Cpu.stopped, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView_q]

structure ScalarArgs (again adx : Bool) (base : Val) (s t : Cpu) : Prop where
  point : t.regs.get .rdi = if again then s.regs.get .rsp + 144#64 else s.regs.get .rbx
  scalar : t.regs.get .rsi = base + BitVec.ofInt 64 (if adx then x86ADXScalarDelta else x86ScalarDelta)
  output : t.regs.get .rdx = if again then s.regs.get .rsp else s.regs.get .rsp + 144#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = base + BitVec.ofNat 64 (scalarCallOffset again)
  live : t.ms = none
  memory : t.mem = s.mem

theorem scalar_arguments (again adx : Bool) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (scalarSetupOffset again)) :
    ScalarArgs again adx base s (execute (scalarArgs again) s) := by
  cases again <;> cases adx <;> constructor <;>
    simp (config := {decide := true}) [scalarArgs, scalarSetupOffset, scalarCallOffset,
    x86ScalarDelta, x86ADXScalarDelta, execute, stack_step, move_effect, table_step, live,
    Regs.get_set_ne, pc, BitVec.add_assoc]

#print axioms scalar_arguments_decode
#print axioms scalar_arguments

end Crypto.BlsG1InSubgroup.X86_64

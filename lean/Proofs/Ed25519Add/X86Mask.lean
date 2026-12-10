import Reference.X25519AddField
import Proofs.Poly1305.X86Emit

namespace Crypto.Ed25519.Add.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def captureCarry : Instr := ⟨.bin .sbb .d (.reg .rax) (.reg .rax), 2⟩
def restrictCarry : Instr := ⟨.bin .and .d (.reg .rax) (.imm 38#64), 3⟩

private theorem carry_mask (a : Val) (c : Bool) :
    Value.trunc .d (Value.trunc .d (Flags.sbbResult .d a a c) &&& 38#64) =
      (if c then 38#64 else 0#64) := by
  have cancel : a - a = 0#64 := BitVec.sub_self a
  cases c <;> simp [Flags.sbbResult, Flags.carryVal, cancel] <;> decide

private def afterSbb (s : Cpu) : Cpu :=
  let a := Value.trunc .d (s.regs.get .rax)
  let flags := Flags.sbb .d a a s.flags.cf s.flags
  ((s.setFlags flags).setReg .d .rax (Flags.sbbResult .d a a s.flags.cf)).setRip (s.rip + 2#64)

private theorem step_sbb (s : Cpu) (live : s.ms = none) :
    step captureCarry s = afterSbb s := by
  have lock : (Op.bin .sbb .d (.reg .rax) (.reg .rax)).lockIllegal = false := by decide
  have operands : wellFormed2 (.reg .rax) (.reg .rax) = true := by decide
  simp only [captureCarry, afterSbb, step, Cpu.stopped, live, Option.isSome_none,
    lock, operands, Bool.not_true, Bool.false_eq_true, if_false]
  simp [Cpu.readOperand, Cpu.getReg, Cpu.writeOperand]

private def afterAnd (s : Cpu) : Cpu :=
  let value := Value.trunc .d (Value.trunc .d (s.regs.get .rax) &&& 38#64)
  let (af, after) := s.undefBit
  ((after.setFlags (Flags.logic .d value af s.flags)).setReg .d .rax value).setRip (s.rip + 3#64)

private theorem step_and_mask (s : Cpu) (live : s.ms = none) :
    step restrictCarry s = afterAnd s := by
  simp only [restrictCarry, afterAnd, step, Cpu.stopped, live, Option.isSome_none,
    Bool.false_eq_true, if_false]
  rfl

set_option maxHeartbeats 4000000 in
theorem capture_mask (s : Cpu) (live : s.ms = none) :
    let out := execute [captureCarry, restrictCarry] s
    out.regs.get .rax = (if s.flags.cf then 38#64 else 0#64) ∧
    out.regs.get .rdx = s.regs.get .rdx ∧ out.regs.get .r8 = s.regs.get .r8 ∧
    out.regs.get .r9 = s.regs.get .r9 ∧ out.regs.get .r10 = s.regs.get .r10 ∧
    out.regs.get .r11 = s.regs.get .r11 ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 5#64 := by
  simp only [execute, List.foldl_cons, List.foldl_nil]
  have midLive : (afterSbb s).ms = none := live
  rw [step_sbb s live, step_and_mask (afterSbb s) midLive]
  simp only [afterSbb, afterAnd, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get_set_same,
    Value.writeView]
  simp (config := {decide := true}) [Regs.get_set_ne, carry_mask, live, BitVec.add_assoc]
  cases h : s.flags.cf <;> decide

end Crypto.Ed25519.Add.X86_64

import Proofs.BlsSecretKey.X86Compare
import Proofs.X25519Invert.X86ExponentBranch

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (subWord)
open Crypto.P256.ModAdd.X86_64 (step_sbb_operand)

def maskInstr : Instr := ⟨.bin .sbb .q (.reg .r10) (.reg .r10), 3⟩
def zeroInstr : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r9), 3⟩
def branchInstr : Instr := ⟨.jcc .e 0x15#64, 2⟩

private theorem sbb_self (value : Val) (borrow : Bool) :
    (subWord value value borrow).1 = (if borrow then -1 else 0#64) := by
  cases borrow <;> simp [subWord, Crypto.Poly1305.addWord_result, BitVec.not_eq_neg_add,
    BitVec.add_assoc]
  · rw [BitVec.sub_add_cancel, BitVec.add_neg_eq_sub, BitVec.sub_self]
  · rw [BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
    have cancel : value + -value = 0#64 := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
    rw [cancel, BitVec.zero_add]
    rfl

def masked (s : Cpu) : Cpu :=
  let value := s.regs.get .r10
  { s with
    regs := s.regs.set .r10 (if s.flags.cf then -1 else 0#64)
    flags := Flags.sbb .q value value s.flags.cf s.flags
    rip := s.rip + 3#64 }

private theorem mask_effect (s : Cpu) (live : s.ms = none) : step maskInstr s = masked s := by
  rw [maskInstr, step_sbb_operand _ _ _ _ live (by decide)]
  simp [masked, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, sbb_self]

def tested (s : Cpu) : Cpu :=
  let maskedValue := (s.regs.get .r10) &&& (s.regs.get .r9)
  { s with
    flags := Flags.logic .q maskedValue (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
    rip := s.rip + 3#64 }

private theorem test_effect (s : Cpu) (live : s.ms = none) : step zeroInstr s = tested s := by
  simp [zeroInstr, tested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  rfl

def accepts (s : Cpu) : Prop := s.flags.cf = true ∧ s.regs.get .r9 ≠ 0#64

instance (s : Cpu) : Decidable (accepts s) := inferInstanceAs (Decidable (_ = true ∧ _ ≠ 0#64))

structure Branch (s out : Cpu) : Prop where
  position : out.rip = s.rip + (if accepts s then 8#64 else 29#64)
  registers : out.regs = (masked s).regs
  memory : out.mem = s.mem
  live : out.ms = none

theorem branch_effect (s : Cpu) (live : s.ms = none) (canonicalTarget : canonical (s.rip + 29#64) = true) :
    Branch s (execute test s) := by
  have folded : execute test s = step branchInstr (tested (masked s)) := by
    change step branchInstr (step zeroInstr (step maskInstr s)) = _
    rw [mask_effect _ live, test_effect (masked s) (show (masked s).ms = none from live)]
  have place : (tested (masked s)).rip + 2#64 + 21#64 = s.rip + 29#64 := by
    simp only [tested, masked, BitVec.add_assoc]
    rfl
  have ready : (tested (masked s)).ms = none := live
  rw [folded, branchInstr, step_jcc _ _ ready (by intro _; rwa [place])]
  refine ⟨?_, rfl, rfl, live⟩
  change (if Cc.e.eval (tested (masked s)).flags then (tested (masked s)).rip + 2#64 + 21#64
    else (tested (masked s)).rip + 2#64) = _
  rw [place]
  have full (v : Val) : 18446744073709551615#64 &&& v = v := by
    exact BitVec.allOnes_and
  cases carry : s.flags.cf <;>
    simp [tested, masked, accepts, carry, Cc.eval, Flags.logic, Flags.fromResult,
      Value.isZero, Regs.get_set_ne, BitVec.add_assoc, full]
  split <;> rfl

end Crypto.BlsSecretKey.X86_64

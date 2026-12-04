import Proofs.Curve25519Sub.Decode
import Proofs.Curve25519Sub.FinalArithmetic
import Proofs.X25519Add.X86Arithmetic
import Proofs.X25519Add.X86Mask
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

namespace Crypto.Curve25519Sub.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)
open Crypto.X25519.Add (Word Words mask38)
open Crypto.X25519.Add.X86_64 (loads stores captureCarry restrictCarry resultWords memoryWords)

def difference : List Instr :=
  [⟨.bin .sub .q (.reg .r8) (.mem (fromReg .rdx 0)), 3⟩,
   ⟨.bin .sbb .q (.reg .r9) (.mem (fromReg .rdx 8)), 4⟩,
   ⟨.bin .sbb .q (.reg .r10) (.mem (fromReg .rdx 16)), 4⟩,
   ⟨.bin .sbb .q (.reg .r11) (.mem (fromReg .rdx 24)), 4⟩]

def foldLow : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩

def foldWords : List Instr :=
  [foldLow, ⟨.bin .sbb .q (.reg .r9) (.imm 0), 4⟩,
   ⟨.bin .sbb .q (.reg .r10) (.imm 0), 4⟩, ⟨.bin .sbb .q (.reg .r11) (.imm 0), 4⟩]

def program : List Instr :=
  loads ++ difference ++ [captureCarry, restrictCarry] ++ foldWords ++
    [captureCarry, restrictCarry, foldLow] ++ stores ++ [returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

private theorem sub_word_no_borrow (a b : Word) : (subWord a b false).1 = a - b := by
  simp [subWord]

private theorem sbb_word (a b : Word) (borrow : Bool) :
    Flags.sbbResult .q a b borrow = (subWord a b borrow).1 := by
  cases borrow <;> simp [Flags.sbbResult, Flags.carryVal, subWord]

private theorem sbb_carry (a b : Word) (borrow : Bool) (flags : Flags) :
    (Flags.sbb .q a b borrow flags).cf = (subWord a b borrow).2 := by
  cases borrow <;> simp [Flags.sbb, Flags.sbbCF, Value.uval, X86.Size.bits, subWord]

private theorem sub_carry (a b : Word) (flags : Flags) :
    (Flags.sub .q a b flags).cf = (subWord a b false).2 := by
  simp [Flags.sub, Flags.subCF, Value.uval, X86.Size.bits, subWord]

private theorem step_sub_operand (s : Cpu) (dst : GPR) (src : Operand) (len : Nat)
    (live : s.ms = none) (unlocked : (Op.bin .sub .q (.reg dst) src).lockIllegal = false) :
    step ⟨.bin .sub .q (.reg dst) src, len⟩ s =
      let a := s.regs.get dst
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
      ((s.setFlags (Flags.sub .q a b s.flags)).setReg .q dst (subWord a b false).1).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  have shape : wellFormed2 (.reg dst) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, shape, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Flags.subResult, sub_word_no_borrow]

private theorem step_sbb_operand (s : Cpu) (dst : GPR) (src : Operand) (len : Nat)
    (live : s.ms = none) (unlocked : (Op.bin .sbb .q (.reg dst) src).lockIllegal = false) :
    step ⟨.bin .sbb .q (.reg dst) src, len⟩ s =
      let a := s.regs.get dst
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
      ((s.setFlags (Flags.sbb .q a b s.flags.cf s.flags)).setReg .q dst (subWord a b s.flags.cf).1).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  have shape : wellFormed2 (.reg dst) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, shape, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, sbb_word]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem difference_effect (s : Cpu) (live : s.ms = none) :
    let out := execute difference s
    (resultWords out, out.flags.cf) = subLimbs (resultWords s) (memoryWords s (s.regs.get .rdx)) ∧
    out.regs.get .rdi = s.regs.get .rdi ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [difference, execute, step_sub_operand, step_sbb_operand, live,
    sub_carry, sbb_carry, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, fromReg,
    Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, resultWords, memoryWords, subLimbs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem fold_effect (s : Cpu) (live : s.ms = none) (carry : Bool)
    (mask : s.regs.get .rax = mask38 carry) :
    let out := execute foldWords s
    (resultWords out, out.flags.cf) = subBorrow38 (resultWords s, carry) ∧
    out.regs.get .rdi = s.regs.get .rdi ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [foldWords, foldLow, execute, step_sub_operand, step_sbb_operand,
    live, sub_carry, sbb_carry, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Value.writeView, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, resultWords, subBorrow38, subLimbs, mask]

set_option maxRecDepth 8192 in
theorem last_fold_effect (s : Cpu) (live : s.ms = none) (carry : Bool)
    (mask : s.regs.get .rax = mask38 carry) :
    let out := execute [foldLow] s
    resultWords out = subLastBorrow38 (resultWords s, carry) ∧
    out.regs.get .rdi = s.regs.get .rdi ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 3#64 := by
  simp (config := {decide := true}) [foldLow, execute, step_sub_operand, live,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView,
    Regs.get_set_same, Regs.get_set_ne, resultWords, subLastBorrow38, sub_word_no_borrow, mask]

end Crypto.Curve25519Sub.X86_64

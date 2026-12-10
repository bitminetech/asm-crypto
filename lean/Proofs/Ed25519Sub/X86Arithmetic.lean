import Models.Ed25519SubImage
import Proofs.Curve25519Sub.Decode
import Proofs.Ed25519Sub.X86Mask
import Proofs.Curve25519Sub.FinalArithmetic
import Proofs.X25519Add.X86Arithmetic
import Proofs.X25519Add.X86Mask
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

namespace Crypto.Ed25519.Sub.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)
open Crypto.X25519.Add (Word Words mask38)
open Crypto.X25519.Add.X86_64 (resultWords memoryWords)
open Crypto.Curve25519Sub (subWord subLimbs subBorrow38 subLastBorrow38)
open Crypto.Poly1305.X86_64 (loadWord saveWord load_word_effect)
abbrev decodeChunk := Crypto.X25519.Add.X86_64.decodeChunk

def loads : List Instr :=
  [loadWord .r8 .rdi 0 3, loadWord .r9 .rdi 8 4, loadWord .r10 .rdi 16 4, loadWord .r11 .rdi 24 4]

def stores : List Instr :=
  [saveWord .rdx 0 .r8 3, saveWord .rdx 8 .r9 4, saveWord .rdx 16 .r10 4, saveWord .rdx 24 .r11 4]

def difference : List Instr :=
  [⟨.bin .sub .q (.reg .r8) (.mem (fromReg .rsi 0)), 3⟩,
   ⟨.bin .sbb .q (.reg .r9) (.mem (fromReg .rsi 8)), 4⟩,
   ⟨.bin .sbb .q (.reg .r10) (.mem (fromReg .rsi 16)), 4⟩,
   ⟨.bin .sbb .q (.reg .r11) (.mem (fromReg .rsi 24)), 4⟩]

def foldLow : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩

def foldWords : List Instr :=
  [foldLow, ⟨.bin .sbb .q (.reg .r9) (.imm 0), 4⟩,
   ⟨.bin .sbb .q (.reg .r10) (.imm 0), 4⟩, ⟨.bin .sbb .q (.reg .r11) (.imm 0), 4⟩]

def status : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def program : List Instr :=
  loads ++ difference ++ [captureCarry, restrictCarry] ++ foldWords ++
    [captureCarry, restrictCarry, foldLow] ++ stores ++ [status, returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

theorem read_loads (s : Cpu) (live : s.ms = none) :
    let out := execute loads s
    resultWords out = memoryWords s (s.regs.get .rdi) ∧
    out.regs.get .rsi = s.regs.get .rsi ∧ out.regs.get .rdx = s.regs.get .rdx ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [execute, loads, load_word_effect, live, Cpu.setRip,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, resultWords, memoryWords]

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
    (resultWords out, out.flags.cf) = subLimbs (resultWords s) (memoryWords s (s.regs.get .rsi)) ∧
    out.regs.get .rdx = s.regs.get .rdx ∧ out.mem = s.mem ∧ out.ms = none ∧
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
    out.regs.get .rdx = s.regs.get .rdx ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [foldWords, foldLow, execute, step_sub_operand, step_sbb_operand,
    live, sub_carry, sbb_carry, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Value.writeView, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, resultWords, subBorrow38, subLimbs, mask]

set_option maxRecDepth 8192 in
theorem last_fold_effect (s : Cpu) (live : s.ms = none) (carry : Bool)
    (mask : s.regs.get .rax = mask38 carry) :
    let out := execute [foldLow] s
    resultWords out = subLastBorrow38 (resultWords s, carry) ∧
    out.regs.get .rdx = s.regs.get .rdx ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 3#64 := by
  simp (config := {decide := true}) [foldLow, execute, step_sub_operand, live,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView,
    Regs.get_set_same, Regs.get_set_ne, resultWords, subLastBorrow38, sub_word_no_borrow, mask]

end Crypto.Ed25519.Sub.X86_64

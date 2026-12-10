import Proofs.X25519Add.Decode
import Proofs.X25519Add.Limbs
import Proofs.Ed25519Add.X86Mask
import Models.Ed25519AddImage
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

namespace Crypto.Ed25519.Add.X86_64

open X86
open Crypto.X25519.Add
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect saveWord step_mov step_add_operand step_adc_operand add_carry adc_carry)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes == #[0x19, 0xc0] then some captureCarry
  else Crypto.X25519.Add.X86_64.decodeChunk bytes

def loads : List Instr :=
  [loadWord .r8 .rdi 0 3, loadWord .r9 .rdi 8 4, loadWord .r10 .rdi 16 4, loadWord .r11 .rdi 24 4]

def sum : List Instr :=
  [⟨.bin .add .q (.reg .r8) (.mem (fromReg .rsi 0)), 3⟩,
   ⟨.bin .adc .q (.reg .r9) (.mem (fromReg .rsi 8)), 4⟩,
   ⟨.bin .adc .q (.reg .r10) (.mem (fromReg .rsi 16)), 4⟩,
   ⟨.bin .adc .q (.reg .r11) (.mem (fromReg .rsi 24)), 4⟩]

def foldLow : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩

def foldWords : List Instr :=
  [foldLow, ⟨.bin .adc .q (.reg .r9) (.imm 0), 4⟩,
   ⟨.bin .adc .q (.reg .r10) (.imm 0), 4⟩, ⟨.bin .adc .q (.reg .r11) (.imm 0), 4⟩]

def stores : List Instr :=
  [saveWord .rdx 0 .r8 3, saveWord .rdx 8 .r9 4, saveWord .rdx 16 .r10 4, saveWord .rdx 24 .r11 4]

def status : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def program : List Instr :=
  loads ++ sum ++ [captureCarry, restrictCarry] ++ foldWords ++
    [captureCarry, restrictCarry, foldLow] ++ stores ++ [status, returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

def resultWords (s : Cpu) : Words :=
  ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11⟩

def memoryWords (s : Cpu) (address : Val) : Words :=
  ⟨s.mem.readSize .q address, s.mem.readSize .q (address + 8),
   s.mem.readSize .q (address + 16), s.mem.readSize .q (address + 24)⟩

theorem read_loads (s : Cpu) (live : s.ms = none) :
    let out := execute loads s
    resultWords out = memoryWords s (s.regs.get .rdi) ∧
    out.regs.get .rsi = s.regs.get .rsi ∧ out.regs.get .rdx = s.regs.get .rdx ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [execute, loads, load_word_effect, live, Cpu.setRip,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, resultWords, memoryWords]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem sum_effect (s : Cpu) (live : s.ms = none) :
    let out := execute sum s
    (resultWords out, out.flags.cf) = addLimbs (resultWords s) (memoryWords s (s.regs.get .rsi)) ∧
    out.regs.get .rdx = s.regs.get .rdx ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [sum, execute, step_add_operand, step_adc_operand, live,
    add_carry, adc_carry, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, fromReg,
    Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, resultWords, memoryWords, addLimbs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem fold_effect (s : Cpu) (live : s.ms = none) (carry : Bool)
    (mask : s.regs.get .rax = mask38 carry) :
    let out := execute foldWords s
    (resultWords out, out.flags.cf) = addCarry38 (resultWords s, carry) ∧
    out.regs.get .rdx = s.regs.get .rdx ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [foldWords, foldLow, execute, step_add_operand, step_adc_operand,
    live, add_carry, adc_carry, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Value.writeView, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, resultWords, addCarry38, addLimbs, mask]

set_option maxRecDepth 8192 in
theorem last_fold_effect (s : Cpu) (live : s.ms = none) (carry : Bool)
    (mask : s.regs.get .rax = mask38 carry) :
    let out := execute [foldLow] s
    resultWords out = addLastCarry38 (resultWords s, carry) ∧
    out.regs.get .rdx = s.regs.get .rdx ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 3#64 := by
  simp (config := {decide := true}) [foldLow, execute, step_add_operand, live,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView,
    Regs.get_set_same, Regs.get_set_ne, resultWords, addLastCarry38, Crypto.Poly1305.addWord_add, mask]

end Crypto.Ed25519.Add.X86_64

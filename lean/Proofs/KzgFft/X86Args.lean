import Proofs.KzgFft.X86Operations
import Proofs.KzgFft.Operands
import Proofs.KzgFft.X86Locate

namespace Crypto.Kzg.Fft.X86_64
open Crypto.Kzg.Fft.Image
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6400000
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

def site : Field → Nat
  | .mul => 174
  | .sub => 193
  | .add => 212
  | .double => 357
  | .scale => 384

def startPC : Field → Nat
  | .mul => 157
  | .sub => 179
  | .add => 198
  | .double => 344
  | .scale => 365

def argSize : Field → Nat
  | .mul => 17
  | .sub => 14
  | .add => 14
  | .double => 13
  | .scale => 19

def delta (adx : Bool) : Field → Int
  | .mul => mulDelta adx
  | .sub => subDelta adx
  | .add => addDelta adx
  | .double => addDelta adx
  | .scale => mulDelta adx

def arguments (adx : Bool) : Field → List Instr
  | .mul => productArgs
  | .sub => diffArgs
  | .add => sumArgs
  | .double => doubleArgs
  | .scale => scaleArgs

def callCode (adx : Bool) : Field → List Instr
  | .mul => productCall adx
  | .sub => diffCall adx
  | .add => sumCall adx
  | .double => doubleCall adx
  | .scale => scaleCall adx

theorem call_bytes (adx : Bool) (c : Field) :
    callCode adx c = [callAt (site c) (delta adx c)] := by
  cases c <;> cases adx <;> decide +kernel

def first (s : Cpu) : Field → BitVec 64
  | .mul => s.mem.readSize .q (s.regs.get .rsp + 48#64)
  | .sub => s.mem.readSize .q (s.regs.get .rsp + 40#64)
  | .add => s.mem.readSize .q (s.regs.get .rsp + 40#64)
  | .double => s.regs.get .rsp
  | .scale => (s.regs.get .r14 <<< 5) + s.regs.get .rbx

def second (s : Cpu) : Field → BitVec 64
  | .mul => s.regs.get .r12 + (s.regs.get .rax <<< 5)
  | .sub => s.regs.get .rsp
  | .add => s.regs.get .rsp
  | .double => s.regs.get .rsp
  | .scale => s.regs.get .rsp + 56#64

def third (s : Cpu) : Field → BitVec 64
  | .mul => s.regs.get .rsp
  | .sub => s.mem.readSize .q (s.regs.get .rsp + 48#64)
  | .add => s.regs.get .rsp + 56#64
  | .double => s.regs.get .rsp + 56#64
  | .scale => s.regs.get .rsp

def Prepared (c : Field) (s t : Cpu) : Prop :=
  t.regs.get .rdi = first s c ∧ t.regs.get .rsi = second s c ∧ t.regs.get .rdx = third s c ∧
  t.rip = s.rip + BitVec.ofNat 64 (argSize c) ∧ t.regs.get .rsp = s.regs.get .rsp ∧
  t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15

theorem prepare_effect (adx : Bool) (c : Field) (s : Cpu) (live : s.ms = none) :
    Prepared c s (execute (arguments adx c) s) := by
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  cases c
  · simp only [arguments,productArgs_bytes,productArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl,
      step_mov_reg_mem _ _ _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,diffArgs_bytes,diffArgsOps,execute,List.foldl_cons,List.foldl_nil]
    conv =>
      enter [3,2,2]
      rw [step_mov_reg_mem _ _ _ live rfl]
    rw [
      step_lea .q .rsi _ (by exact live) rfl,
      step_mov_reg_mem _ _ _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,sumArgs_bytes,sumArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,doubleArgs_bytes,doubleArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,scaleArgs_bytes,scaleArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_reg _ _ _ (by exact live),
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_add_reg_reg .q _ _ (by exact live),
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]

end Crypto.Kzg.Fft.X86_64

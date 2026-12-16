import Proofs.KzgQuotientInDomain.X86Latch
import Proofs.KzgQuotientInDomain.Site
import Proofs.KzgBatchInverse.X86Locate

namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Kzg.QuotientInDomain.Image
set_option maxRecDepth 22000
set_option maxHeartbeats 6400000
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

def site : Site → Nat
  | .sub => 73
  | .mul => 98
  | .batch => 143
  | .diff => 193
  | .scale => 219
  | .weight => 250
  | .add => 267

def startPC : Site → Nat
  | .sub => 53
  | .mul => 78
  | .batch => 126
  | .diff => 174
  | .scale => 198
  | .weight => 224
  | .add => 255

def argSize : Site → Nat
  | .sub => 20
  | .mul => 20
  | .batch => 17
  | .diff => 19
  | .scale => 21
  | .weight => 26
  | .add => 12

def delta (adx : Bool) : Site → Int
  | .sub => subDelta adx
  | .mul => mulDelta adx
  | .batch => batchDelta adx
  | .diff => subDelta adx
  | .scale => mulDelta adx
  | .weight => mulDelta adx
  | .add => addDelta adx

def arguments (adx : Bool) : Site → List Instr
  | .sub => subArgs
  | .mul => mulArgs
  | .batch => batchArgs adx
  | .diff => diffArgs
  | .scale => scaleArgs
  | .weight => weightArgs
  | .add => addArgs

def callCode (adx : Bool) : Site → List Instr
  | .sub => subCall adx
  | .mul => mulCall adx
  | .batch => batchCall adx
  | .diff => diffCall adx
  | .scale => scaleCall adx
  | .weight => weightCall adx
  | .add => addCall adx

theorem call_bytes (adx : Bool) (c : Site) :
    callCode adx c = [callAt (site c) (delta adx c)] := by
  cases c <;> cases adx <;> decide +kernel

def first (s : Cpu) : Site → BitVec 64
  | .sub => s.regs.get .rbp
  | .mul => s.regs.get .rbp
  | .batch => s.regs.get .r15
  | .diff => (index s <<< 5) + s.regs.get .r12
  | .scale => s.regs.get .rsp
  | .weight => s.regs.get .rsp + 40#64
  | .add => s.regs.get .rbx

def second (s : Cpu) : Site → BitVec 64
  | .sub => s.regs.get .r14 + (index s <<< 5)
  | .mul => s.regs.get .rsp
  | .batch => s.rip + 11730#64
  | .diff => s.regs.get .r13
  | .scale => (index s <<< 5) + s.regs.get .r14
  | .weight => s.regs.get .r14 + 262144#64 + (index s <<< 5)
  | .add => s.regs.get .rsp

def third (s : Cpu) : Site → BitVec 64
  | .sub => s.regs.get .rsp
  | .mul => s.regs.get .r15 + (index s <<< 5)
  | .batch => s.regs.get .r14 + 262144#64
  | .diff => s.regs.get .rsp
  | .scale => s.regs.get .rsp + 40#64
  | .weight => s.regs.get .rsp
  | .add => s.regs.get .rsp + 40#64

def Prepared (c : Site) (s t : Cpu) : Prop :=
  t.regs.get .rdi = first s c ∧ t.regs.get .rsi = second s c ∧ t.regs.get .rdx = third s c ∧
  t.rip = s.rip + BitVec.ofNat 64 (argSize c) ∧ t.regs.get .rsp = s.regs.get .rsp ∧
  t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15

theorem prepare_effect (adx : Bool) (c : Site) (s : Cpu) (live : s.ms = none) :
    Prepared c s (execute (arguments adx c) s) := by
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  cases c
  · simp only [arguments,subArgs_bytes,subArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl,
      step_mov_reg_reg _ _ _ (by exact live)]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,mulArgs_bytes,mulArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_mov_reg_reg _ _ _ (by exact live),
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,batchArgs_bytes,batchArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdx _ (by exact live) rfl,
      step_mov_reg_reg _ _ _ (by exact live),
      step_lea .q .rsi _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,diffArgs_bytes,diffArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_add_reg_reg .q _ _ (by exact live),
      step_lea .q .rdx _ (by exact live) rfl,
      step_mov_reg_reg _ _ _ (by exact live)]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,scaleArgs_bytes,scaleArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_add_reg_reg .q _ _ (by exact live),
      step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,weightArgs_bytes,weightArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
    exact BitVec.add_comm _ _
  · simp only [arguments,addArgs_bytes,addArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]

end Crypto.Kzg.QuotientInDomain.X86_64

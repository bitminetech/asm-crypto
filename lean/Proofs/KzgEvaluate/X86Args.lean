import Proofs.KzgEvaluate.X86Latch
import Proofs.KzgEvaluate.Site
import Proofs.KzgBatchInverse.X86Locate

namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Kzg.Evaluate.Image
set_option maxRecDepth 22000
set_option maxHeartbeats 6400000
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

def site : Site → Nat
  | .sub => 284
  | .batch => 325
  | .scale => 395
  | .weight => 422
  | .add => 439
  | .power => 554
  | .minus => 571
  | .factor => 588
  | .finish => 636

def startPC : Site → Nat
  | .sub => 264
  | .batch => 312
  | .scale => 372
  | .weight => 400
  | .add => 427
  | .power => 541
  | .minus => 559
  | .factor => 576
  | .finish => 624

def argSize : Site → Nat
  | .sub => 20
  | .batch => 13
  | .scale => 23
  | .weight => 22
  | .add => 12
  | .power => 13
  | .minus => 12
  | .factor => 12
  | .finish => 12

def delta (adx : Bool) : Site → Int
  | .sub => subDelta adx
  | .batch => batchDelta adx
  | .scale => mulDelta adx
  | .weight => mulDelta adx
  | .add => addDelta adx
  | .power => powerDelta adx
  | .minus => subDelta adx
  | .factor => mulDelta adx
  | .finish => mulDelta adx

def arguments (adx : Bool) : Site → List Instr
  | .sub => subArgs
  | .batch => batchArgs adx
  | .scale => scaleArgs
  | .weight => weightArgs
  | .add => addArgs
  | .power => powerArgs
  | .minus => minusArgs
  | .factor => factorArgs
  | .finish => finishArgs

def callCode (adx : Bool) : Site → List Instr
  | .sub => subCall adx
  | .batch => batchCall adx
  | .scale => scaleCall adx
  | .weight => weightCall adx
  | .add => addCall adx
  | .power => powerCall adx
  | .minus => minusCall adx
  | .factor => factorCall adx
  | .finish => finishCall adx

theorem call_bytes (adx : Bool) (c : Site) :
    callCode adx c = [callAt (site c) (delta adx c)] := by
  cases c <;> cases adx <;> decide +kernel

def first (s : Cpu) : Site → BitVec 64
  | .sub => s.regs.get .r12
  | .batch => s.regs.get .r14
  | .scale => s.regs.get .rbp + (index s <<< 5)
  | .weight => s.regs.get .rsp
  | .add => s.regs.get .rbx
  | .power => s.regs.get .r12
  | .minus => s.regs.get .rsp
  | .factor => s.regs.get .rbx
  | .finish => s.regs.get .rsp

def second (s : Cpu) : Site → BitVec 64
  | .sub => s.regs.get .r13 + (index s <<< 5)
  | .batch => s.rip + 12232#64
  | .scale => s.regs.get .r13 + (index s <<< 5)
  | .weight => s.regs.get .r15 + (index s <<< 5)
  | .add => s.regs.get .rsp + 40#64
  | .power => s.regs.get .rsp + 40#64
  | .minus => s.regs.get .r13
  | .factor => s.regs.get .rsp + 40#64
  | .finish => s.regs.get .rsp + 40#64

def third (s : Cpu) : Site → BitVec 64
  | .sub => (index s <<< 5) + s.regs.get .r14
  | .batch => s.regs.get .r15
  | .scale => s.regs.get .rsp
  | .weight => s.regs.get .rsp + 40#64
  | .add => s.regs.get .rsp
  | .power => s.regs.get .rsp
  | .minus => s.regs.get .rsp + 40#64
  | .factor => s.regs.get .rsp
  | .finish => s.regs.get .rbx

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
      step_add_reg_reg .q _ _ (by exact live),
      step_mov_reg_reg _ _ _ (by exact live)]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,batchArgs_bytes,batchArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_reg .q .rdx .r15 (by exact live),
      step_mov_reg_reg _ _ _ (by exact live),
      step_lea .q .rsi _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,scaleArgs_bytes,scaleArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_lea .q .rdx _ (by exact live) rfl,
      step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,weightArgs_bytes,weightArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,addArgs_bytes,addArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,powerArgs_bytes,powerArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,minusArgs_bytes,minusArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdi _ (by exact live) rfl,
      step_mov_reg_reg _ _ _ (by exact live),
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,factorArgs_bytes,factorArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,finishArgs_bytes,finishArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]

end Crypto.Kzg.Evaluate.X86_64

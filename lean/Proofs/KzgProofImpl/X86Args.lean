import Proofs.KzgProofImpl.X86Latch
import Proofs.KzgProofImpl.Operands
import Proofs.KzgBatchInverse.X86Locate

namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Kzg.ProofImpl.Image
set_option maxRecDepth 22000
set_option maxHeartbeats 6400000
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

def site : Site → Nat
  | .shift => 100
  | .den => 129
  | .batch => 175
  | .scale => 322

def startPC : Site → Nat
  | .shift => 76
  | .den => 105
  | .batch => 154
  | .scale => 290

def argSize : Site → Nat
  | .shift => 24
  | .den => 24
  | .batch => 21
  | .scale => 32

def delta (adx : Bool) : Site → Int
  | .shift => subDelta adx
  | .den => subDelta adx
  | .batch => batchDelta adx
  | .scale => mulDelta adx

def arguments (adx : Bool) : Site → List Instr
  | .shift => shiftArgs
  | .den => denArgs
  | .batch => batchArgs adx
  | .scale => scaleArgs

def callCode (adx : Bool) : Site → List Instr
  | .shift => shiftCall adx
  | .den => denCall adx
  | .batch => batchCall adx
  | .scale => scaleCall adx

theorem call_bytes (adx : Bool) (c : Site) :
    callCode adx c = [callAt (site c) (delta adx c)] := by
  cases c <;> cases adx <;> decide +kernel

def first (s : Cpu) : Site → BitVec 64
  | .shift => s.regs.get .rbp + (index s <<< 5)
  | .den => s.regs.get .r13 + (index s <<< 5)
  | .batch => s.regs.get .r13 + 262144#64
  | .scale => s.regs.get .r13 + (index s <<< 5) + 131072#64

def second (s : Cpu) : Site → BitVec 64
  | .shift => s.regs.get .r15
  | .den => s.regs.get .r12
  | .batch => s.rip + 11286#64
  | .scale => s.regs.get .r13 + (index s <<< 5) + 393216#64

def third (s : Cpu) : Site → BitVec 64
  | .shift => s.regs.get .r13 + (index s <<< 5) + 131072#64
  | .den => s.regs.get .r13 + (index s <<< 5) + 262144#64
  | .batch => s.regs.get .r13 + 393216#64
  | .scale => s.regs.get .r13 + (index s <<< 5) + 524288#64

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
  · simp only [arguments,shiftArgs_bytes,shiftArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_lea .q .rdi _ (by exact live) rfl,
      step_mov_reg_reg _ _ _ (by exact live),
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,denArgs_bytes,denArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_lea .q .rdi _ (by exact live) rfl,
      step_mov_reg_reg _ _ _ (by exact live),
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,index,counter,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,batchArgs_bytes,batchArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdx _ (by exact live) rfl,
      step_lea .q .rdi _ (by exact live) rfl,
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

end Crypto.Kzg.ProofImpl.X86_64

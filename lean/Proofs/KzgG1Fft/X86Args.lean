import Proofs.KzgG1Fft.X86Operations
import Proofs.KzgG1Fft.Site
import Proofs.KzgG1Fft.X86Indices

namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Kzg.G1Fft.Image
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6400000
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

def site : Site → Nat
  | .canonical => 131
  | .mul => 154
  | .neg => 172
  | .diff => 194
  | .sum => 216

def startPC : Site → Nat
  | .canonical => 131
  | .mul => 136
  | .neg => 159
  | .diff => 177
  | .sum => 199

def argSize : Site → Nat
  | .canonical => 0
  | .mul => 18
  | .neg => 13
  | .diff => 17
  | .sum => 17

def delta (adx : Bool) : Site → Int
  | .canonical => canonicalDelta adx
  | .mul => mulDelta adx
  | .neg => negDelta adx
  | .diff => addDelta adx
  | .sum => addDelta adx

def arguments (adx : Bool) : Site → List Instr
  | .canonical => []
  | .mul => productArgs
  | .neg => negArgs
  | .diff => diffArgs
  | .sum => sumArgs

def callCode (adx : Bool) : Site → List Instr
  | .canonical => canonicalCall adx
  | .mul => productCall adx
  | .neg => negCall adx
  | .diff => diffCall adx
  | .sum => sumCall adx

theorem call_bytes (adx : Bool) (c : Site) :
    callCode adx c = [callAt (site c) (delta adx c)] := by
  cases c <;> cases adx <;> decide +kernel

def first (s : Cpu) : Site → BitVec 64
  | .canonical => s.regs.get .rdi
  | .mul => s.mem.readSize .q (s.regs.get .rsp + 8#64)
  | .neg => s.regs.get .rsp + 16#64
  | .diff => s.mem.readSize .q (s.regs.get .rsp)
  | .sum => s.mem.readSize .q (s.regs.get .rsp)

def second (s : Cpu) : Site → BitVec 64
  | .canonical => s.regs.get .rsi
  | .mul => s.regs.get .rsp + 304#64
  | .neg => s.regs.get .rsp + 160#64
  | .diff => s.regs.get .rsp + 160#64
  | .sum => s.regs.get .rsp + 16#64

def third (s : Cpu) : Site → BitVec 64
  | .canonical => s.regs.get .rdx
  | .mul => s.regs.get .rsp + 16#64
  | .neg => s.regs.get .rdx
  | .diff => s.mem.readSize .q (s.regs.get .rsp + 8#64)
  | .sum => s.regs.get .rsp + 160#64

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
  · simp [Prepared,arguments,execute,first,second,third,argSize,live]
  · simp only [arguments,productArgs_bytes,productArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,negArgs_bytes,negArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_lea .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,diffArgs_bytes,diffArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_mov_reg_mem .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]
  · simp only [arguments,sumArgs_bytes,sumArgsOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem .q .rdi _ (by exact live) rfl,
      step_lea .q .rsi _ (by exact live) rfl,
      step_lea .q .rdx _ (by exact live) rfl]
    simp (config := {decide := true}) [Prepared,first,second,third,argSize,
      Cpu.getReg,Cpu.readMem,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
      fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]

end Crypto.Kzg.G1Fft.X86_64

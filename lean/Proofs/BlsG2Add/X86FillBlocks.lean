import Proofs.BlsG2Add.X86FillWrite
import Proofs.BlsG2Add.X86ComparePath

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6300000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.HMACSHA256.ARM64 (writeWords)

def oneAddressing (pc : Nat) (off : Val) : List Instr :=
  [leaQ .rcx (relative (BitVec.ofInt 64 (x86MontgomeryOneDelta - pc - 7))) 7,leaQ .rdx (fromReg .r13 off) 4]

def preparedOne (pc : Nat) (off : Val) (s : Cpu) := execute (oneAddressing pc off) s

theorem copy_prefix (pc : Nat) (off : Val) (s : Cpu) (live : s.ms = none) :
    preparedOne pc off s =
      {s with
        regs := (s.regs.set .rcx (s.rip+7#64+BitVec.ofInt 64 (x86MontgomeryOneDelta - pc - 7))).set .rdx (s.regs.get .r13+off),
        rip := s.rip+11#64} := by
  let disp := BitVec.ofInt 64 (x86MontgomeryOneDelta - pc - 7)
  let t := step (leaQ .rcx (relative disp) 7) s
  have first : t = {s with regs := s.regs.set .rcx (s.rip+7#64+disp),rip := s.rip+7#64} := by
    simp [t,leaQ,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,Cpu.setReg,Cpu.setRip,Value.writeView_q,
      relative,Ea.addr,Ea.offset,BitVec.add_assoc]
  change step (leaQ .rdx (fromReg .r13 off) 4) t = _
  rw [show step (leaQ .rdx (fromReg .r13 off) 4) t = _ from lea_reg _ _ _ _ _ (by rw [first]; exact live),first]
  simp [Regs.get_set_ne,BitVec.add_assoc,disp]

structure FillBlock (s t : Cpu) (off : Val) (words : Nat → Val) (n size : Nat) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .r13+off) words n
  held (r : GPR) : r ≠ .rcx → r ≠ .rdx → r ≠ .rax → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip+BitVec.ofNat 64 size
  live : t.ms = none

theorem fill_copy {base : Val} {pc : Nat} {s : Cpu} (off : Val) (live : s.ms = none)
    (loc : s.rip = base+BitVec.ofNat 64 pc)
    (sourceValid : (laneRegion (oneRegion base).base).Valid)
    (destinationValid : (laneRegion (s.regs.get .r13+off)).Valid)
    (apart : (laneRegion (s.regs.get .r13+off)).Disjoint (laneRegion (oneRegion base).base)) :
    FillBlock s (execute (fillOne pc off) s) off (wordAt (byteView s.mem) (oneRegion base).base) 6 57 := by
  let t := preparedOne pc off s
  have init := copy_prefix pc off s live
  have dst : t.regs.get .rdx = s.regs.get .r13+off := by
    change (preparedOne pc off s).regs.get .rdx = _
    rw [init,Regs.get_set_same]
  have src : t.regs.get .rcx = (oneRegion base).base := by
    change (preparedOne pc off s).regs.get .rcx = _
    rw [init,Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ .rcx by decide),Regs.get_set_same,loc]
    change base+BitVec.ofNat 64 pc+7#64+BitVec.ofInt 64 (x86MontgomeryOneDelta - pc - 7) =
      base+BitVec.ofInt 64 x86MontgomeryOneDelta
    simp only [BitVec.add_assoc]
    rw [show BitVec.ofNat 64 pc = BitVec.ofInt 64 (Int.ofNat pc) from rfl,
      ← show BitVec.ofInt 64 7 = 7#64 from rfl,← BitVec.ofInt_add,← BitVec.ofInt_add]
    have total : Int.ofNat pc + (7 + (x86MontgomeryOneDelta - (pc : Int) - 7)) = x86MontgomeryOneDelta  := by
      change ((pc : Int) + (7 + (x86MontgomeryOneDelta - (pc : Int) - 7))) = x86MontgomeryOneDelta
      omega
    rw [total]
  have mem : t.mem = s.mem := by change (preparedOne pc off s).mem = _; rw [init]
  have next : t.rip = s.rip+11#64 := by change (preparedOne pc off s).rip = _; rw [init]
  have running : t.ms = none := by change (preparedOne pc off s).ms = _; rw [init]; exact live
  have facts := copy_facts t running (src.symm ▸ sourceValid) (dst.symm ▸ destinationValid)
    (by rw [dst,src]; exact apart) 6 (by decide)
  have shape : execute (fillOne pc off) s = copied 6 t := by
    change execute (oneAddressing pc off ++ (List.range 6 |>.map copyWord).flatten) s = _
    rw [execute_append]
    rfl
  rw [shape]
  refine ⟨?_,?_,?_,facts.live⟩
  · rw [facts.memory,mem,dst,src]
    simp only [byteView_read64]
    rfl
  · intro r others notD notA
    rw [facts.kept r notA,show t = _ from init,Regs.get_set_ne _ _ _ _ (Ne.symm notD),
      Regs.get_set_ne _ _ _ _ (Ne.symm others)]
  · rw [facts.pc,next,BitVec.add_assoc]
    rfl

theorem fill_zero (s : Cpu) (off : Val) (width n : Nat) (live : s.ms = none) :
    FillBlock s (execute (zeroWords off width n) s) off (fun _ => 0) n (width+2+7*n) := by
  let t := zeroPrepared s off width
  have init := zero_prepared s off width live
  have ready : t.ms = none := by change (zeroPrepared s off width).ms = _; rw [init]; exact live
  have memory : t.mem = s.mem := by change (zeroPrepared s off width).mem = _; rw [init]
  have ptr : t.regs.get .rcx = s.regs.get .r13+off := by
    change (zeroPrepared s off width).regs.get .rcx = _
    rw [init,Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .rcx by decide),Regs.get_set_same]
  have clear : t.regs.get .rax = 0#64 := by
    change (zeroPrepared s off width).regs.get .rax = _
    rw [init,Regs.get_set_same]
    rfl
  have after : t.rip = s.rip+BitVec.ofNat 64 (width+2) := by change (zeroPrepared s off width).rip = _; rw [init]
  rw [zero_code]
  have facts := zero_fold t ready n
  refine ⟨?_,?_,?_,facts.live⟩
  · rw [facts.memory,memory,ptr,clear]
    rfl
  · intro r other _ notA
    rw [facts.kept r other,show t = _ from init,Regs.get_set_ne _ _ _ _ (Ne.symm notA),
      Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  · rw [facts.pc,after,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]

end Crypto.BlsG2Add.X86_64

import Proofs.BlsPsi2.X86Memory
import Proofs.BlsPsi.X86ADXLocal
import Proofs.BlsPsi.X86ADXCapture

import Proofs.BlsPsi2.X86Select

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsPsi2.X86_64 (advanceReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsPsi2.X86Memory (load store read_step write_step)
open Crypto.BlsPsi2.X86Memory (lea_reg)
open Crypto.BlsG1Add.X86_64 (logicState)

def normalizeWord (n : Nat) : List Instr :=
  let off := BitVec.ofNat 64 (8*n)
  let width := if n = 0 then 3 else 4
  [load .rax .rcx off width,store .rdx .rax off width]

def copyMontgomeryOne : List Instr := (List.range 6).flatMap normalizeWord
def zeroWord : List Instr := [store .rcx .rax 0 3,advanceReg .rcx]
def zero : List Instr := (List.range 6).flatMap (fun _ => zeroWord)

theorem normalize_code : checkPacket 440 copyMontgomeryOne = true := by decide +kernel
theorem zero_code : checkPacket 496 zero = true := by decide +kernel
theorem normalize_straight : straight copyMontgomeryOne = true := by decide +kernel
theorem zero_straight : straight zero = true := by decide +kernel

structure NormalizeWord (s t : Cpu) (n : Nat) : Prop where
  mem : t.mem = s.mem.writeSize .q (s.regs.get .rdx+BitVec.ofNat 64 (8*n))
    (s.mem.readSize .q (s.regs.get .rcx+BitVec.ofNat 64 (8*n)))
  pc : t.rip = s.rip+BitVec.ofNat 64 (if n = 0 then 6 else 8)
  live : t.ms = none
  stable : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r

structure ZeroWord (s t : Cpu) : Prop where
  mem : t.mem = s.mem.writeSize .q (s.regs.get .rcx) 0#64
  pc : t.rip = s.rip+7#64
  live : t.ms = none
  next : t.regs.get .rcx = s.regs.get .rcx+8#64
  clear : t.regs.get .rax = 0#64
  stable : ∀ r, r ≠ .rcx → t.regs.get r = s.regs.get r

set_option maxRecDepth 14000 in
theorem normal_word (s : Cpu) (n : Nat) (live : s.ms = none) :
    NormalizeWord s (execute (normalizeWord n) s) n := by
  simp only [normalizeWord,execute,List.foldl_cons,List.foldl_nil]
  rw [read_step _ _ _ _ _ live,write_step _ _ _ _ _ (by exact live)]
  refine ⟨?_,?_,live,?_⟩
  · simp (config := {decide := true}) only [Regs.get_set_same,Regs.get_set_ne]
  · change s.rip+BitVec.ofNat 64 (if n = 0 then 3 else 4)+
      BitVec.ofNat 64 (if n = 0 then 3 else 4) = _
    split <;> simp only [BitVec.add_assoc] <;> rfl
  · intro r other
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm other)]

set_option maxRecDepth 14000 in
theorem written_zero (s : Cpu) (clear : s.regs.get .rax = 0#64) (live : s.ms = none) :
    ZeroWord s (execute zeroWord s) := by
  change ZeroWord s (step (moveAddress .rcx .rcx 8 4) (step (store .rcx .rax 0 3) s))
  rw [write_step _ _ _ _ _ live,show step (moveAddress .rcx .rcx 8 4) _ = _ from
    lea_reg _ .rcx .rcx 8 4 (by exact live)]
  refine ⟨?_,?_,live,?_,?_,?_⟩
  · change s.mem.writeSize .q (s.regs.get .rcx+0#64) (s.regs.get .rax) = _
    rw [BitVec.add_zero,clear]
  · change s.rip+3#64+4#64 = s.rip+7#64
    rw [BitVec.add_assoc]
    rfl
  · change (s.regs.set .rcx (s.regs.get .rcx+8#64)).get .rcx = _
    exact Regs.get_set_same _ _ _
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rax)).trans clear
  · intro r other
    exact Regs.get_set_ne _ _ _ _ (Ne.symm other)

end Crypto.BlsPsi.X86_64.ADX

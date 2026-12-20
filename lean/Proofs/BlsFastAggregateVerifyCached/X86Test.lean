import Proofs.BlsFastAggregateVerifyCached.X86Zero

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Scan

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.Poly1305.X86_64 (loadWord saveWord execute_append load_word_effect save_word_effect)

open Crypto.BlsG1Double.X86_64 (testWord fold_effect reduceOne)
open Crypto.Poly1305.X86_64 (lea_word_effect leaWord)

open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

def tested (s : Cpu) := execute (zeroTest ++ [gate]) s

structure Result (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if (readWords (byteView s.mem) (s.regs.get .rsp+96#64)).value == 0 then 90#64 else 54#64
  mem : t.mem = s.mem
  dir : t.flags.df = s.flags.df
  live : t.ms = none
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem result (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+90#64) = true) :
    Result s (tested s) := by
  have p := scan_effect s live
  have z := zero_flag s live
  have same : execute zeroTest s = step compare (scanned s) := by
    rw [zeroTest,execute_append];rfl
  have eq (u : Cpu) (ok : u.ms = none) :
      (step compare u).rip = u.rip + 3#64 ∧ (step compare u).mem = u.mem ∧
      (step compare u).ms = none ∧ (step compare u).flags.df = u.flags.df ∧
      (step compare u).regs = u.regs := by
    rw [compare,step_test_reg_reg .q .rax .rax (show Live u from ok)]
    exact ⟨rfl,rfl,ok,rfl,rfl⟩
  obtain ⟨pc,mem,ok,df,regs⟩ := eq (scanned s) p.live
  have position : (execute zeroTest s).rip = s.rip+52#64 := by
    rw [same,pc,p.pc,BitVec.add_assoc];rfl
  have allowed : canonical ((execute zeroTest s).rip+2#64+36#64) = true := by
    rw [position,BitVec.add_assoc,BitVec.add_assoc];exact can
  have active : (execute zeroTest s).ms = none := same.symm ▸ ok
  have words : readLimbs s.mem (s.regs.get .rsp+96#64) =
      readWords (byteView s.mem) (s.regs.get .rsp+96#64) := by
    simp only [readLimbs,readWords,byteView_read64]
    rfl
  rw [words,reduced_zero] at z
  rw [tested,execute_append]
  change Result s (step gate (execute zeroTest s))
  rw [gate,BlsXmd.X86_64.branch _ _ _ active allowed]
  refine ⟨?_,?_,?_,active,?_⟩
  · simp only [Cc.eval,z,position,BitVec.add_assoc]
    split <;> rfl
  · exact (congrArg Cpu.mem same).trans (mem.trans p.memory)
  · exact (congrArg (fun u : Cpu => u.flags.df) same).trans (df.trans p.direction)
  · intro r na nc
    change (execute zeroTest s).regs.get r = _
    rw [same,regs];exact p.kept r na nc

#print axioms result

end Crypto.BlsFastAggregateVerifyCached.X86_64.Scan

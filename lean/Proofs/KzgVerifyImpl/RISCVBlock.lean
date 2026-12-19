import Proofs.KzgVerifyImpl.RISCVTwist
import Proofs.KzgVerifyImpl.RISCVStart
import Proofs.BlsSkToPk.RISCVBlock

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000

namespace Crypto.Kzg.VerifyImpl.RISCV64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def block (c : Chunk) (s : CPU) := copyPrefix s c.words

theorem cycle_effect (s : CPU) (i : Nat) :
    copyPrefix s (i+1) = execute copyCycle (copyPrefix s i) := by
  rw [copyPrefix,Crypto.BlsG1Mul.Standard.RISCV64.copy_exact.2]
  rfl

structure IndexFacts (c : Chunk) (s t : CPU) (n : Nat) : Prop where
  source : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8*n)
  dest : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8*n)
  frame : ∀ r : Reg, r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → r ≠ 7#5 → t.reg r = s.reg r
  pc : t.pc = s.pc + (if n < c.words then 0#64 else 18#64)

theorem prefix_facts (c : Chunk) (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 c.words)
    (n : Nat) (bound : n ≤ c.words) : IndexFacts c s (copyPrefix s n) n := by
  cases c
  · have h := Crypto.BlsG1Mul.Standard.RISCV64.copy_prefix_registers s count n bound
    exact ⟨h.source,h.dest,h.frame,h.pc⟩
  · have h := Crypto.BlsSkToPk.RISCV64.copy_prefix_registers true s count n bound
    exact ⟨h.source,h.dest,h.frame,h.pc⟩
  · have h := Crypto.BlsSkToPk.RISCV64.copy_prefix_registers false s count n bound
    exact ⟨h.source,h.dest,h.frame,h.pc⟩

  · have h := Twist.copy_prefix_registers s count n bound
    exact ⟨h.source,h.dest,h.frame,h.pc⟩
  · have h := Crypto.BlsSkToPk.RISCV64.copy_prefix_registers false s count n bound
    exact ⟨h.source,h.dest,h.frame,h.pc⟩
  · have h := Twist.copy_prefix_registers s count n bound
    exact ⟨h.source,h.dest,h.frame,h.pc⟩
  · have h := Crypto.BlsSkToPk.RISCV64.copy_prefix_registers false s count n bound
    exact ⟨h.source,h.dest,h.frame,h.pc⟩

structure Copied (c : Chunk) (s t : CPU) : Prop where
  mem : t.mem = copyWords (s.mem) (s.reg 30#5) (s.reg 29#5) c.words
  pc : t.pc = s.pc + BitVec.ofNat 64 (c.finish - c.body)
  stack : t.reg 2#5 = s.reg 2#5
  key : t.reg 9#5 = s.reg 9#5
  msg : t.reg 18#5 = s.reg 18#5
  sig : t.reg 19#5 = s.reg 19#5
  work : t.reg 20#5 = s.reg 20#5
  pool : t.reg 5#5 = s.reg 5#5
  valid : t.reg 21#5 = s.reg 21#5

theorem block_effect (c : Chunk) (s : CPU)
    (count : s.reg 7#5 = BitVec.ofNat 64 c.words)
    (source : (⟨s.reg 29#5,8*c.words⟩ : Region).Valid)
    (target : (⟨s.reg 30#5,8*c.words⟩ : Region).Valid)
    (apart : (⟨s.reg 30#5,8*c.words⟩ : Region).Disjoint ⟨s.reg 29#5,8*c.words⟩) :
    Copied c s (block c s) := by
  have h := prefix_facts c s count c.words le_rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases c
    · exact Crypto.BlsG1Mul.Standard.RISCV64.copy_prefix_memory s count target source apart 18 le_rfl
    · exact Crypto.BlsSkToPk.RISCV64.copy_prefix_memory true s count target source apart 12 le_rfl
    · exact Crypto.BlsSkToPk.RISCV64.copy_prefix_memory false s count target source apart 6 le_rfl
    · exact Twist.copy_prefix_memory s count target source apart 24 le_rfl
    · exact Crypto.BlsSkToPk.RISCV64.copy_prefix_memory false s count target source apart 6 le_rfl
    · exact Twist.copy_prefix_memory s count target source apart 24 le_rfl
    · exact Crypto.BlsSkToPk.RISCV64.copy_prefix_memory false s count target source apart 6 le_rfl
  · rw [block,h.pc,if_neg (Nat.lt_irrefl _)]
    cases c <;> rfl
  all_goals exact h.frame _ (by decide) (by decide) (by decide) (by decide)

#print axioms cycle_effect
#print axioms prefix_facts
#print axioms block_effect

end Crypto.Kzg.VerifyImpl.RISCV64

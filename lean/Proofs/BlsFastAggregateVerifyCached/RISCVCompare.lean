import Proofs.BlsFastAggregateVerifyCached.RISCVStatus
import Proofs.BlsFastAggregateVerifyCached.RISCVAhead
import Proofs.BlsKeyCacheFill.Comparison

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.BlsKeyCacheFill (Word compareAt difference)

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

set_option maxHeartbeats 6000000

def compareStart : List Op := [scalar (.addi 29 26 8) 4,scalar (.add 30 0 25) 2,
  scalar (.addi 7 0 6) 2, scalar (.addi 5 0 0) 2]
def body : List Op := [scalar (.load .double 6 29 0) 4,scalar (.load .double 28 30 0) 4,
  scalar (.xor 6 6 28) 4,scalar (.or 5 5 6) 4,scalar (.addi 29 29 8) 2,scalar (.addi 30 30 8) 2,
  scalar (.addi 7 7 (-1#64)) 2]
def back := [scalar (.branch .ne 7 0 (-22#64)) 4]
def compareWord := body ++ back
def compareEnd := [scalar (.branch .ne 5 0 16) 4]

theorem compare_checked : checkFragment 214 compareStart = true ∧
    checkFragment 224 compareWord = true ∧ checkFragment 250 compareEnd = true := by
  decide +kernel

structure Compared (s t : CPU) (lo hi acc remaining pc : Word) : Prop where
  atPC : t.pc = pc
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  index : t.reg 18#5 = s.reg 18#5
  cache : t.reg 19#5 = s.reg 19#5
  bound : t.reg 20#5 = s.reg 20#5
  keys : t.reg 9#5 = s.reg 9#5
  key : t.reg 25#5 = s.reg 25#5
  entry : t.reg 26#5 = s.reg 26#5
  r3 : t.reg 3#5 = s.reg 3#5
  r4 : t.reg 4#5 = s.reg 4#5
  r21 : t.reg 21#5 = s.reg 21#5
  r22 : t.reg 22#5 = s.reg 22#5
  r23 : t.reg 23#5 = s.reg 23#5
  r24 : t.reg 24#5 = s.reg 24#5
  lhs : t.reg 29#5 = lo
  rhs : t.reg 30#5 = hi
  diff : t.reg 5#5 = acc
  count : t.reg 7#5 = remaining

theorem compare_initial (s : CPU) :
    Compared s (execute compareStart s) (s.reg 26#5 + 8#64) (s.reg 25#5) 0#64 6#64 (s.pc + 10#64) := by
  unfold compareStart
  constructor <;> simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

theorem back_effect (s : CPU) :
    execute back s = {s with pc := s.pc + if s.reg 7#5 = 0#64 then 4#64 else -22#64} := by
  unfold back
  by_cases h : s.regs[7] = 0#64
  all_goals simp (config := {decide := true}) [h,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg]

theorem body_effect (s : CPU) :
    Compared s (execute body s) (s.reg 29#5 + 8#64) (s.reg 30#5 + 8#64)
      (s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5))) (s.reg 7#5 - 1#64)
      (s.pc + 22#64) := by
  unfold body
  constructor <;> simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem Compared.finish {s t : CPU} {a b c n p : Word} (h : Compared s t a b c n p) :
    Compared s (execute back t) a b c n (p + if n = 0#64 then 4#64 else -22#64) := by
  rw [back_effect]
  refine ⟨?_,h.memory,h.stack,h.index,h.cache,h.bound,h.keys,h.key,h.entry,
    h.r3,h.r4,h.r21,h.r22,h.r23,h.r24,h.lhs,h.rhs,h.diff,h.count⟩
  simp only [h.atPC,h.count]

theorem compare_next (s : CPU) :
    Compared s (execute compareWord s) (s.reg 29#5 + 8#64) (s.reg 30#5 + 8#64)
      (s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5))) (s.reg 7#5 - 1#64)
      (if s.reg 7#5 = 1#64 then s.pc + 26#64 else s.pc) := by
  unfold compareWord
  have splitBody : execute (body ++ back) s = execute back (execute body s) := by simp only [execute,List.foldl_append]
  rw [splitBody]
  have h := (body_effect s).finish
  have e : s.pc + 22#64 + (if s.reg 7#5 - 1#64 = 0#64 then 4#64 else -22#64) =
      (if s.reg 7#5 = 1#64 then s.pc + 26#64 else s.pc) := by
    split <;> split <;> bv_omega
  rw [e] at h
  exact h


open Crypto.BlsFpNeg.ARM64 (readWords)
theorem Compared.stepWord {s t : CPU} {a b c n p : Word} (h : Compared s t a b c n p) :
    Compared s (execute compareWord t) (a+8#64) (b+8#64)
      (c ||| (s.mem.read64 a ^^^ s.mem.read64 b)) (n-1#64)
      (if n = 1#64 then p+26#64 else p) := by
  have k := compare_next t
  rw [h.lhs,h.rhs,h.memory,h.diff,h.count,h.atPC] at k
  exact ⟨k.atPC,k.memory.trans h.memory,k.stack.trans h.stack,k.index.trans h.index,
    k.cache.trans h.cache,k.bound.trans h.bound,k.keys.trans h.keys,k.key.trans h.key,
    k.entry.trans h.entry,
    k.r3.trans h.r3,
    k.r4.trans h.r4,
    k.r21.trans h.r21,
    k.r22.trans h.r22,
    k.r23.trans h.r23,
    k.r24.trans h.r24,k.lhs,k.rhs,k.diff,k.count⟩

def comparison (s : CPU) := execute compareWord (execute compareWord (execute compareWord (execute compareWord (execute compareWord (execute compareWord (execute compareStart s))))))

theorem compare_all (s : CPU) :
    Compared s (comparison s) (s.reg 26#5 + 56#64) (s.reg 25#5 + 48#64)
      (compareAt s.mem (s.reg 26#5) (s.reg 25#5)) 0#64 (s.pc+36#64) := by
  have h := (compare_initial s).stepWord.stepWord.stepWord.stepWord.stepWord.stepWord
  simpa [comparison,compareAt,difference,readWords,BitVec.add_assoc] using h

theorem compare_end (s : CPU) :
    execute compareEnd s = {s with pc := s.pc + if s.reg 5#5 = 0#64 then 4#64 else 16#64} := by
  unfold compareEnd
  by_cases h : s.regs[5] = 0#64
  all_goals simp (config := {decide := true}) [h,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg]

#print axioms compare_checked
#print axioms compare_initial
#print axioms back_effect
#print axioms body_effect
#print axioms Compared.finish
#print axioms compare_next
#print axioms Compared.stepWord
#print axioms compare_all
#print axioms compare_end

end Crypto.BlsFastAggregateVerifyCached.RISCV64

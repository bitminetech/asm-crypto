import Proofs.BlsG1Neg.RISCV64CodeFrame
import Proofs.BlsFpNeg.RISCV64Result

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpNeg (modulus modulusWords negateWords)
open Crypto.BlsFpNeg.RISCV64 (memoryWords writeResult native_registers localClobbers)
open Crypto.Poly1305.RISCV64 (execute align_link)

def called (s : CPU) : CPU := call.step (prepared s)
def afterFp (s : CPU) : CPU := execute fpProgram (called s)

private theorem call_effect (base : Addr) (s : CPU) (whereCall : s.pc = callPC base) :
    call.step s = {s.put 1#5 (resume base) with pc := calleeBase base} := by
  change {s.put 1#5 (s.pc + 4#64) with
    pc := s.pc + BitVec.ofInt 64 (riscvFpNegDelta - riscvCallOffset)} = _
  rw [whereCall, callee_address, resume_pc]

theorem called_effect {base : Addr} (c : Invocation base) :
    called c.cpu = {(prepared c.cpu).put 1#5 (resume base) with pc := calleeBase base} := by
  apply call_effect
  rw [prepared_pc, c.pc]
  rfl

structure CalleeEffect (s out : CPU) : Prop where
  memory : out.mem = writeResult s.mem (s.reg 10#5)
    (negateWords (memoryWords s (s.reg 11#5)))
  reference : Crypto.BlsFpNeg.Result (memoryWords s (s.reg 11#5)).bytes
    (negateWords (memoryWords s (s.reg 11#5))).bytes
  returns : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5

theorem fp_effect (s : CPU) (returnAligned : (s.reg 1#5).toNat % 2 = 0)
    (constant : memoryWords s (s.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset) = modulusWords)
    (reduced : (memoryWords s (s.reg 11#5)).value < modulus)
    (outputExtent : (⟨s.reg 10#5, 48⟩ : Region).Valid)
    (poolExtent : (⟨s.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset, 48⟩ : Region).Valid)
    (separate : (⟨s.reg 10#5, 48⟩ : Region).Disjoint
      ⟨s.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset, 48⟩) :
    CalleeEffect s (execute fpProgram s) := by
  obtain ⟨memory, returns, reference⟩ :=
    Crypto.BlsFpNeg.RISCV64.serial s constant reduced outputExtent poolExtent separate
  exact ⟨memory, reference, returns.trans (align_link _ returnAligned), native_registers _ 2#5 (by decide)⟩

end Crypto.BlsG1Neg.RISCV64

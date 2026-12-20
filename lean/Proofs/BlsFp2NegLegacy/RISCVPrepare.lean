import Proofs.BlsFp2NegLegacy.RISCVCode
import Proofs.BlsFp2MulNr.RISCVCopy

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copyLoop runCopy)
open Crypto.BlsFp2MulNr.RISCV64 (copy_prefix_effect)

def setupCopy (high : Bool) : List Op :=
  [if high then scalar (.addi 29 18 48) 4 else scalar (.add 29 0 18) 2,
   scalar (.add 30 0 2) 2, scalar (.addi 7 0 6) 2].map .core

def setupCall (high : Bool) : List Op :=
  [scalar (.add 10 0 2) 2,
   if high then scalar (.addi 11 9 48) 4 else scalar (.add 11 0 9) 2].map .core

theorem prepare_split (high : Bool) :
    prepare high = setupCopy high ++ copyLoop ++ setupCall high := by cases high <;> rfl

def offset (high : Bool) : Addr := if high then 48 else 0
def operand (high : Bool) (s : CPU) : Addr := s.reg 18#5 + offset high

theorem start_copy (high : Bool) (s : CPU) :
    let t := runDecoded (setupCopy high) s
    source t = operand high s ∧ target t = s.reg 2#5 ∧ t.mem = s.mem ∧
    t.pc = s.pc + (if high then 8#64 else 6#64) ∧ t.reg 7#5 = 6#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 := by
  cases high <;>
    simp (config := {decide := true}) [setupCopy, source, target, operand, offset, runDecoded, scalar,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem setup_call (high : Bool) (s : CPU) :
    let t := runDecoded (setupCall high) s
    t.reg 10#5 = s.reg 2#5 ∧ t.reg 11#5 = s.reg 9#5 + offset high ∧ t.mem = s.mem ∧
    t.pc = s.pc + (if high then 6#64 else 4#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 := by
  cases high <;>
    simp (config := {decide := true}) [setupCall, offset, runDecoded, scalar, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

def prepared (high : Bool) (s : CPU) :=
  runDecoded (setupCall high) (runCopy (runDecoded (setupCopy high) s) 6)

structure Prepared (high : Bool) (s t : CPU) : Prop where
  input : t.reg 10#5 = s.reg 2#5
  output : t.reg 11#5 = s.reg 9#5 + offset high
  memory : t.mem = copyWords s.mem (s.reg 2#5) (operand high s) 6
  pc : t.pc = s.pc + (if high then 32#64 else 28#64)
  stack : t.reg 2#5 = s.reg 2#5
  savedResult : t.reg 9#5 = s.reg 9#5
  savedInput : t.reg 18#5 = s.reg 18#5

theorem prepare_effect (high : Bool) (s : CPU)
    (stack : (copiedRegion (s.reg 2#5) 6).Valid)
    (input : (copiedRegion (operand high s) 6).Valid)
    (separate : (copiedRegion (s.reg 2#5) 6).Disjoint (copiedRegion (operand high s) 6)) :
    Prepared high s (prepared high s) := by
  obtain ⟨src, dst, mem, pc, count, sp, res, arg⟩ := start_copy high s
  have copied := copy_prefix_effect _ count (by rw [dst]; exact stack) (by rw [src]; exact input)
    (by rw [dst, src]; exact .inr separate) 6 (by decide)
  unfold prepared
  obtain ⟨a, b, m, p, st, d, r⟩ := setup_call high (runCopy (runDecoded (setupCopy high) s) 6)
  refine ⟨a.trans (copied.stack.trans sp), ?_, ?_, ?_, st.trans (copied.stack.trans sp),
    d.trans (copied.dstSaved.trans res), r.trans (copied.srcSaved.trans arg)⟩
  · rw [b, copied.dstSaved, res]
  · rw [m, copied.memory, dst, src, mem]
  · rw [p, copied.pc, if_pos rfl, pc, BitVec.add_assoc, BitVec.add_assoc]
    cases high <;> rfl

#print axioms prepare_effect

end Crypto.BlsFp2NegLegacy.RISCV64

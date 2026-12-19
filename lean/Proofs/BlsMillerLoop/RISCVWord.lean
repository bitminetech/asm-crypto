import Proofs.BlsMillerLoop.RISCVEffects
import Proofs.BlsMillerLoop.Transfer
import Proofs.BlsFp12CyclotomicPow.RISCVSeedReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op scalar scalar_step execute copyCycle
  copy_loop_reg copy_prefix loop)
open Crypto.BlsFp12Conjugate (copiedRegion)

def setCopy (sq : Bool) : List Op :=
  [if sq then scalar (.add 29 0 20) 2 else scalar (.addi 29 20 288) 4,
   scalar (.add 30 0 9) 2,scalar (.addi 7 0 72) 4]

theorem copy_shape (sq : Bool) : copyBack sq = setCopy sq ++ copyCycle := rfl

variable {s : CPU} {b : Buffers}

theorem set_copy (a : Pointers b s) (sq : Bool) :
    let u := execute (setCopy sq) s
    u.reg 29 = b.src sq ∧ u.reg 30 = b.f ∧ u.reg 7 = 72#64 ∧
      u.pc = s.pc + (if sq then 8#64 else 10#64) ∧ u.mem = s.mem ∧
      u.reg 2 = s.reg 2 ∧ Carried s u := by
  cases sq <;> dsimp only <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try apply Carried.mk
  all_goals simp (config := {decide := true}) [setCopy,execute,scalar_step,Instruction.step,
    CPU.advance,CPU.reg,CPU.put,Buffers.src,Buffers.temp,← a.work,← a.acc,BitVec.add_assoc]

theorem copy_saved (s : CPU) (n : Nat) :
    Carried s (loop copyCycle n s) ∧ (loop copyCycle n s).reg 2 = s.reg 2 := by
  refine ⟨?_,?_⟩
  · constructor <;> apply copy_loop_reg <;> decide
  · apply copy_loop_reg <;> decide

theorem copied (a : Pointers b s) (valid : b.Valid) (sq : Bool) :
    let t := loop copyCycle 72 (execute (setCopy sq) s)
    CopyBack b (b.src sq) s.mem t.mem ∧ Carried s t ∧ t.reg 2 = s.reg 2 ∧
      t.pc = s.pc + (if sq then 26#64 else 28#64) := by
  let u := execute (setCopy sq) s
  obtain ⟨src,dst,count,pc,mem,sp,keep⟩ := set_copy a sq
  have dv : (copiedRegion (u.reg 30) 72).Valid := by rw [show u.reg 30 = b.f from dst];exact valid.output
  have sv : (copiedRegion (u.reg 29) 72).Valid := by rw [show u.reg 29 = b.src sq from src];exact (valid.src sq).1
  have apart : (copiedRegion (u.reg 30) 72).Disjoint (copiedRegion (u.reg 29) 72) := by
    rw [show u.reg 30 = b.f from dst,show u.reg 29 = b.src sq from src]
    exact valid.apart sq
  obtain ⟨h,last⟩ := copy_prefix u 72 (by decide) dv sv apart count 72 (by decide)
  obtain ⟨regs,stack⟩ := copy_saved u 72
  refine ⟨moved_complete valid ?_,keep.trans regs,stack.trans sp,?_⟩
  · rw [h.memory]
    simp only [u,mem,dst,src,moved]
  · rw [last,if_pos (by decide),show u.pc = _ from pc,BitVec.add_assoc]
    cases sq <;> rfl

#print axioms copy_shape
#print axioms set_copy
#print axioms copy_saved
#print axioms copied

end Crypto.BlsMillerLoop.RISCV64

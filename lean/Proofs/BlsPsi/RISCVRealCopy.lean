import Proofs.BlsPsi.RISCVArguments
import Proofs.BlsFp2Mul.RISCVCopy

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_advance pc_advance pc_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.BlsPsi2.RISCVScalar (addImmediate step_addi)
open Crypto.BlsPsi2.RISCV64 (moveReg loadImmediate move_effect immediate_effect)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy source target)

def coordinateOffset (y : Bool) : Addr := if y then 96#64 else 0#64

def copyArgs (y : Bool) : List Op :=
  (if y then [addImmediate 29 2 96 4] else [moveReg 29 2]) ++
    [addImmediate 30 2 192 4,loadImmediate 7 6]

def copySetupOffset (y : Bool) : Nat := if y then 124 else 80
def copyLoopOffset (y : Bool) : Nat := if y then 134 else 88

theorem copy_checked (y : Bool) : checkFragment riscvInstructions (copySetupOffset y) (copyArgs y) = true ∧
    checkFragment riscvInstructions (copyLoopOffset y) copyLoop = true := by cases y <;> decide +kernel

structure CopyArguments (y : Bool) (s t : CPU) : Prop where
  source : source t = s.reg 2+coordinateOffset y
  target : target t = s.reg 2+192#64
  count : t.reg 7 = 6#64
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc+BitVec.ofNat 64 (if y then 10 else 8)
  mem : t.mem = s.mem

theorem copy_arguments (y : Bool) (s : CPU) : CopyArguments y s (runDecoded (copyArgs y) s) := by
  cases y <;> constructor <;>
    simp (config := {decide := true}) only [copyArgs,coordinateOffset,Bool.false_eq_true,if_true,if_false,
      List.cons_append,List.nil_append,runDecoded,List.foldl_cons,List.foldl_nil,move_effect,step_addi,
      immediate_effect,source,target,reg_put,reg_advance,pc_put,pc_advance,memory_advance,
      if_pos,if_neg,BitVec.add_zero,BitVec.add_assoc] <;> rfl

def realReady (y : Bool) (s : CPU) := runDecoded (copyArgs y) s
def realCopied (y : Bool) (s : CPU) := runCopy (realReady y s) 6

structure RealCopied (y : Bool) (s t : CPU) : Prop where
  memory : t.mem = copyWords s.mem (s.reg 2+192#64) (s.reg 2+coordinateOffset y) 6
  pc : t.pc = s.pc+BitVec.ofNat 64 (if y then 28 else 26)
  stack : t.reg 2 = s.reg 2

theorem real_copied (y : Bool) (s : CPU)
    (output : (copiedRegion (s.reg 2+192#64) 6).Valid)
    (input : (copiedRegion (s.reg 2+coordinateOffset y) 6).Valid)
    (separate : (copiedRegion (s.reg 2+192#64) 6).Disjoint (copiedRegion (s.reg 2+coordinateOffset y) 6)) :
    RealCopied y s (realCopied y s) := by
  let t := realReady y s
  have a : CopyArguments y s t := copy_arguments y s
  have copied := BlsFp2Mul.RISCV64.copy_six t a.count (a.target.symm ▸ output) (a.source.symm ▸ input)
    (.inr (a.target.symm ▸ a.source.symm ▸ separate)) 6 (by decide)
  change RealCopied y s (runCopy t 6)
  refine ⟨?_,?_,copied.stack.trans a.stack⟩
  · rw [copied.memory,a.mem,a.target,a.source]
  · rw [copied.pc,if_pos rfl,a.pc,BitVec.add_assoc]
    cases y <;> rfl

end Crypto.BlsPsi.RISCV64

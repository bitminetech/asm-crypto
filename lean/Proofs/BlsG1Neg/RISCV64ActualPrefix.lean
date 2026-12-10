import Proofs.BlsG1Neg.RISCV64ActualFrame
import Proofs.BlsG1Neg.RISCV64CopyLoop

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.RISCV64 (copyIterations copy_iterations)

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def entered (s : CPU) : CPU :=
  let framed := s.put 2#5 (frameBase s)
  {((framed.put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)) with pc := s.pc + 32#64, mem := frameMemory s}

theorem entered_effect (s : CPU) : execute entry s = entered s := by
  rw [entry, execute_append, frame_enter]
  simp (config := {decide := true}) [entered, execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

inductive Site | x | z | y deriving DecidableEq

def sourceOffset : Site → Addr
  | .x => 0
  | .z => 96
  | .y => 48

def setupWidth : Site → Addr
  | .x => 6
  | .z => 10
  | .y => 8

def setupCode : Site → List Op
  | .x => copyX.take 3
  | .z => copyZ.take 3
  | .y => stage.take 3

def copyStart (site : Site) (s : CPU) : CPU :=
  let source := s.reg 9#5 + sourceOffset site
  let target := if site = .y then s.reg 2#5 else s.reg 18#5 + sourceOffset site
  {(((s.put 29#5 source).put 30#5 target).put 7#5 6#64) with pc := s.pc + setupWidth site}

theorem copy_setup (site : Site) (s : CPU) : execute (setupCode site) s = copyStart site s := by
  cases site <;> simp (config := {decide := true}) [setupCode, copyX, copyZ, stage, Crypto.BlsG1Neg.RISCV64.copyCoordinate,
    copyStart, sourceOffset, setupWidth, execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

def copyRun (site : Site) (s : CPU) : CPU := execute (copyIterations 6) (copyStart site s)

def firstCopy (s : CPU) : CPU := copyRun .x (entered s)
def secondCopy (s : CPU) : CPU := copyRun .z (firstCopy s)

def staged (s : CPU) : CPU := copyRun .y (secondCopy s)

def prepared (s : CPU) : CPU :=
  let data := staged s
  {((data.put 10#5 (data.reg 2#5)).put 11#5 (data.reg 18#5 + 48#64)) with
    pc := data.pc + 6#64}

theorem arguments_effect (s : CPU) :
    execute arguments s = {((s.put 10#5 (s.reg 2#5)).put 11#5 (s.reg 18#5 + 48#64)) with
      pc := s.pc + 6#64} := by
  simp (config := {decide := true}) [arguments, execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

def wrapperPrefix : List Op :=
  entry ++ setupCode .x ++ copyIterations 6 ++ setupCode .z ++ copyIterations 6 ++ setupCode .y ++ copyIterations 6 ++ arguments

theorem prefix_effect (s : CPU) : execute wrapperPrefix s = prepared s := by
  unfold wrapperPrefix
  simp only [execute_append, entered_effect, copy_setup]
  change execute arguments (staged s) = _
  rw [arguments_effect]
  rfl

private theorem execute_keeps (ops : List Op) (s : CPU) (r : Reg)
    (safe : ∀ op ∈ ops, op.target ≠ some r) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change (execute tail (op.step s)).reg r = s.reg r
    exact (ih _ (fun i hit => safe i (List.mem_cons_of_mem _ hit))).trans
      (op.keeps_register s r (safe op List.mem_cons_self))

theorem copy_keeps (site : Site) (s : CPU) (r : Reg)
    (saved : r = 2#5 ∨ r = 9#5 ∨ r = 18#5) :
    (copyRun site s).reg r = s.reg r := by
  have check : ((copyIterations 6).all (fun op => decide (op.target ≠ some r))) = true := by
    rcases saved with rfl | rfl | rfl <;> decide +kernel
  have stable : (execute (copyIterations 6) (copyStart site s)).reg r = (copyStart site s).reg r :=
    execute_keeps _ _ _ (fun instr seen => of_decide_eq_true (List.all_eq_true.mp check instr seen))
  have setup : (copyStart site s).reg r = s.reg r := by
    rcases saved with rfl | rfl | rfl <;>
      cases site <;> simp (config := {decide := true}) [copyStart, CPU.reg, CPU.put]
  exact stable.trans setup

theorem copy_outcome (site : Site) (s : CPU) :
    (copyRun site s).pc = s.pc + setupWidth site + 18#64 ∧
      (copyRun site s).mem = copiedMemory 6 s.mem
        (s.reg 9#5 + sourceOffset site) (if site = .y then s.reg 2#5 else s.reg 18#5 + sourceOffset site) := by
  have count : (copyStart site s).reg 7#5 = 6#64 := by
    simp (config := {decide := true}) [copyStart, CPU.reg, CPU.put]
  have atLoop := copy_iterations 6 (copyStart site s) (by decide) count
  have cursors : (copyStart site s).reg 29#5 = s.reg 9#5 + sourceOffset site ∧
      (copyStart site s).reg 30#5 = (if site = .y then s.reg 2#5 else s.reg 18#5 + sourceOffset site) := by
    simp (config := {decide := true}) [copyStart, CPU.reg, CPU.put]
  exact ⟨atLoop.pc, by simpa only [cursors.1, cursors.2, show (copyStart site s).mem = s.mem from rfl]
    using atLoop.memory⟩

end Crypto.BlsG1Neg.RISCV64Actual

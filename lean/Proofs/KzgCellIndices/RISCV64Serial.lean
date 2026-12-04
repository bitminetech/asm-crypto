import Proofs.KzgCellIndices.Decoded
import Proofs.KzgCellIndices.IndexWord

namespace Crypto.KzgCellIndices.RISCV64

open Crypto.RISCV64
open Crypto.Reference.KzgCellIndices

def entry : Instruction := ⟨.branch .eq 11 0 20, 2⟩
def limit : Instruction := ⟨.addi 6 0 128, 4⟩
def readIndex : Instruction := ⟨.load .double 5 10 0, 4⟩
def branchInvalid : Instruction := ⟨.branch .geu 5 6 14, 4⟩
def advanceInput : Instruction := ⟨.addi 10 10 8, 2⟩
def decrement : Instruction := ⟨.addi 11 11 (-1), 2⟩
def branchRemaining : Instruction := ⟨.branch .ne 11 0 (-12), 2⟩

def returnCode (status : Status) : List Instruction :=
  [⟨.addi 10 0 (BitVec.ofNat 64 status.number), 2⟩, ⟨.ret, 2⟩]

theorem instructions_named :
    code = [entry, limit, readIndex, branchInvalid, advanceInput, decrement, branchRemaining] ++
      returnCode .ok ++ returnCode .cellIndex := rfl

/-- Instruction schedule after the nonempty entry has installed the limit. -/
def scanCode : List IndexBytes → List Instruction
  | [] => returnCode .ok
  | index :: rest =>
    [readIndex, branchInvalid] ++
      if indexValue index < cellsPerExtendedBlob
      then [advanceInput, decrement, branchRemaining] ++ scanCode rest
      else returnCode .cellIndex

def invocationCode (indices : List IndexBytes) : List Instruction :=
  if indices.isEmpty then entry :: returnCode .ok else entry :: limit :: scanCode indices

theorem run_append (a b : List Instruction) (cpu : CPU) :
    run (a ++ b) cpu = run b (run a cpu) := by simp [run, List.foldl_append]

theorem scan_bound (indices : List IndexBytes) :
    (scanCode indices).length ≤ 5 * indices.length + 2 := by
  induction indices with
  | nil => decide
  | cons index rest count =>
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · simp [scanCode, valid]
        simp [returnCode] at count
        omega
      · simp [scanCode, returnCode, valid]
        omega

theorem invocation_bound (indices : List IndexBytes) :
    (invocationCode indices).length ≤ 5 * indices.length + 4 := by
  cases indices with
  | nil => decide
  | cons index rest =>
      simp only [invocationCode, List.isEmpty_cons, Bool.false_eq_true, if_false, List.length_cons]
      have count := scan_bound (index :: rest)
      simp only [List.length_cons] at count
      omega

@[simp] private theorem reg_setPC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := rfl

theorem read_and_branch (s : CPU) (limitValue : s.reg 6#5 = 128#64) :
    let word := s.mem.read64 (s.reg 10)
    let out := run [readIndex, branchInvalid] s
    out.pc = s.pc + (if word.toNat < 128 then 8 else 18) ∧
    out.reg 5 = word ∧ out.reg 6 = 128 ∧ out.reg 10 = s.reg 10 ∧ out.reg 11 = s.reg 11 ∧
    out.mem = s.mem ∧ ∀ r, r ≠ 5 → out.reg r = s.reg r := by
  by_cases valid : (s.mem.read64 (s.reg 10#5)).toNat < 128
  all_goals
    simp [run, readIndex, branchInvalid, Instruction.step, Width.load, Branch.taken,
      limitValue, BitVec.ult, valid, BitVec.add_assoc]
  all_goals
    simp only [CPU.reg, CPU.advance, CPU.put, Vector.getElem_set, BitVec.toNat_inj] at *
    simp_all
  intro r unchanged
  simp [Ne.symm unchanged]

theorem advance_and_loop (s : CPU) :
    let out := run [advanceInput, decrement, branchRemaining] s
    let remaining := s.reg 11 - 1
    out.pc = s.pc + (if remaining = 0 then 6 else -8) ∧
    out.reg 6 = s.reg 6 ∧ out.reg 10 = s.reg 10 + 8 ∧ out.reg 11 = remaining ∧
    out.mem = s.mem ∧ ∀ r, r ≠ 10 → r ≠ 11 → out.reg r = s.reg r := by
  by_cases last : s.reg 11#5 + 18446744073709551615#64 = 0#64
  all_goals
    simp [run, advanceInput, decrement, branchRemaining, Instruction.step, Branch.taken,
      BitVec.sub_eq_add_neg, last, BitVec.add_assoc]
  all_goals
    simp only [CPU.reg, CPU.advance, CPU.put, Vector.getElem_set, BitVec.toNat_inj] at *
    simp_all
  intro r otherPtr otherCount
  simp [Ne.symm otherPtr, Ne.symm otherCount]

theorem return_effect (s : CPU) (status : Status) :
    let out := run (returnCode status) s
    out.pc = s.reg 1 &&& ~~~(1 : Addr) ∧
    out.reg 10 = BitVec.ofNat 64 status.number ∧ out.mem = s.mem ∧
    ∀ r, r ≠ 10 → out.reg r = s.reg r := by
  simp [returnCode, run, Instruction.step, CPU.reg, CPU.advance, CPU.put, Vector.getElem_set]
  intro r unchanged
  by_cases zero : r = 0#5 <;> simp_all
  intro same
  exact (unchanged (BitVec.eq_of_toNat_eq same.symm)).elim

end Crypto.KzgCellIndices.RISCV64

import Proofs.BlsFp2SignBit.RISCVStandardCode
import Proofs.BlsFp2SignBit.Arithmetic
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

structure FoldFacts (s out : CPU) : Prop where
  aggregate : out.reg 5#5 = s.reg 5#5 ||| s.mem.read64 (s.reg 29#5)
  cursor : out.reg 29#5 = s.reg 29#5 + 8#64
  count : out.reg 7#5 = s.reg 7#5 - 1#64
  pc : out.pc = if s.reg 7#5 = 1#64 then s.pc + 16#64 else s.pc
  memory : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 9#5 = s.reg 9#5
  input : out.reg 18#5 = s.reg 18#5

private def foldCore : List Op :=
  [scalar (.load .double 6 29 0) 4, scalar (.or 5 5 6) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 7 7 (-1#64)) 2]

private def foldBranch : Op := scalar (.branch .ne 7 0 (-12#64)) 4

private theorem branch_effect (s : CPU) :
    execute [foldBranch] s = {s with pc := if s.reg 7#5 = 0#64 then s.pc + 4#64 else s.pc + (-12#64)} := by
  simp [foldBranch, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken]
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  rw [zero]
  split <;> simp_all [CPU.advance]

private structure CoreFacts (s t : CPU) : Prop where
  aggregate : t.reg 5#5 = s.reg 5#5 ||| s.mem.read64 (s.reg 29#5)
  cursor : t.reg 29#5 = s.reg 29#5 + 8#64
  count : t.reg 7#5 = s.reg 7#5 - 1#64
  pc : t.pc = s.pc + 12#64
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5

set_option maxRecDepth 10000 in
private theorem core_effect (s : CPU) : CoreFacts s (execute foldCore s) := by
  constructor <;>
    simp (config := {decide := true}) [foldCore, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem branch_facts (s t : CPU) (facts : CoreFacts s t) : FoldFacts s (execute [foldBranch] t) := by
  rw [branch_effect]
  refine ⟨facts.aggregate, facts.cursor, facts.count, ?_, facts.memory, facts.stack, facts.output, facts.input⟩
  change (if t.reg 7#5 = 0#64 then t.pc + 4#64 else t.pc + (-12#64)) = _
  have diffZero (count : Addr) : count - 1#64 = 0#64 ↔ count = 1#64 := by
    constructor
    · intro zero
      have next := congrArg (fun x : Addr => x + 1#64) zero
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using next
    · rintro rfl
      rfl
  rw [facts.count, facts.pc]
  by_cases last : s.reg 7#5 = 1#64
  · rw [if_pos ((diffZero _).mpr last), if_pos last, BitVec.add_assoc]
    rfl
  · rw [if_neg (fun h => last ((diffZero _).mp h)), if_neg last, BitVec.add_assoc]
    simp

theorem fold_step (s : CPU) : FoldFacts s (execute foldStep s) := by
  rw [show foldStep = foldCore ++ [foldBranch] from rfl, execute_append]
  exact branch_facts s _ (core_effect s)

def foldCode (n : Nat) : List Op := (List.replicate n foldStep).flatten

def reduceWords (m : Crypto.RISCV64.Memory) (cursor acc : Addr) : Nat → Addr
  | 0 => acc
  | n + 1 => reduceWords m (cursor + 8#64) (acc ||| m.read64 cursor) n

structure Reduction (s out : CPU) (n : Nat) : Prop where
  aggregate : out.reg 5#5 = reduceWords s.mem (s.reg 29#5) (s.reg 5#5) n
  count : out.reg 7#5 = 0#64
  pc : out.pc = if n = 0 then s.pc else s.pc + 16#64
  memory : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 9#5 = s.reg 9#5
  input : out.reg 18#5 = s.reg 18#5

set_option maxRecDepth 11000 in
theorem fold_effect (s : CPU) (n : Nat) (fit : n < 2 ^ 64)
    (count : s.reg 7#5 = BitVec.ofNat 64 n) : Reduction s (execute (foldCode n) s) n := by
  induction n generalizing s with
  | zero => exact ⟨rfl, count, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let next := execute foldStep s
    have step := fold_step s
    have still : next.reg 7#5 = BitVec.ofNat 64 n := by
      rw [step.count, count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have rest := ih next (by omega) still
    have code : foldCode (n + 1) = foldStep ++ foldCode n := by
      simp only [foldCode, List.replicate_succ, List.flatten_cons]
    rw [code, execute_append]
    refine ⟨?_, rest.count, ?_, rest.memory.trans step.memory, rest.stack.trans step.stack,
      rest.output.trans step.output, rest.input.trans step.input⟩
    · rw [rest.aggregate, step.memory, step.cursor, step.aggregate]
      rfl
    · rw [rest.pc, step.pc, count, if_neg (by omega : n + 1 ≠ 0)]
      have one : BitVec.ofNat 64 (n + 1) = 1#64 ↔ n = 0 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
        change n + 1 = 1 ↔ n = 0
        omega
      rw [if_congr one rfl rfl]
      split <;> rfl

end Crypto.BlsFp2SignBit.RISCV64.StandardCall

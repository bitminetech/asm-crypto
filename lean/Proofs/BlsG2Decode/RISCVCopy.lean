import Proofs.BlsG2Decode.RISCVRetirement
import Proofs.BlsG1InSubgroup.RISCVWrapperLoops
import Proofs.BlsFp12Conjugate.CopyMemory

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_zero reg_write reg_advance pc_put pc_write pc_advance memory_write memory_put)
open Crypto.Baseline (Region)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.BlsG1Uncompress.RISCV64 (insn)
open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (copyWords copied_outside source_word copiedRegion)

def copyArgs : List Op := [move 29 2, move 30 18, insn (.addi 7 0 36) 4]

def copyCycle : List Op :=
  [insn (.load .double 28 29 0) 4, insn (.store .double 28 30 0) 4,
    insn (.addi 29 29 8) 2, insn (.addi 30 30 8) 2, insn (.addi 7 7 (-1)) 2,
    insn (.branch .ne 7 0 (-14)) 4]

theorem copy_fragments :
    checkFragment riscvInstructions 54 copyArgs = true ∧
    checkFragment riscvInstructions 62 copyCycle = true := by decide +kernel

theorem copy_args (s : CPU) :
    let t := runDecoded copyArgs s
    t.pc = s.pc + 8#64 ∧ t.reg 29 = s.reg 2 ∧ t.reg 30 = s.reg 18 ∧ t.reg 7 = 36#64 ∧ t.mem = s.mem ∧
    ∀ r : Reg, r ≠ 29 → r ≠ 30 → r ≠ 7 → t.reg r = s.reg r := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) [runDecoded, copyArgs, move, insn, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_advance, pc_put,
    pc_advance, BitVec.add_assoc, zero]
  intro r h1 h2 h3
  by_cases z : r = 0#5
  · subst r
    simp [zero]
  · simp [z, h1, h2, h3]

structure CycleResult (s t : CPU) : Prop where
  pc : t.pc = (if s.reg 7 = 1#64 then s.pc + 18#64 else s.pc)
  source : t.reg 29 = s.reg 29 + 8#64
  destination : t.reg 30 = s.reg 30 + 8#64
  count : t.reg 7 = s.reg 7 - 1#64
  memory : t.mem = s.mem.write64 (s.reg 30) (s.mem.read64 (s.reg 29))
  registers : ∀ r : Reg, r ≠ 7 → r ≠ 28 → r ≠ 29 → r ≠ 30 → t.reg r = s.reg r

private def copyBody : List Op := copyCycle.take 5
private def copyBranch : Op := insn (.branch .ne 7 0 (-14)) 4

private theorem body_effect (s : CPU) :
    let t := runDecoded copyBody s
    t.pc = s.pc + 14#64 ∧ t.reg 29#5 = s.reg 29#5 + 8#64 ∧
    t.reg 30#5 = s.reg 30#5 + 8#64 ∧ t.reg 7#5 = s.reg 7#5 - 1#64 ∧
    t.mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5)) ∧
    ∀ r : Reg, r ≠ 7#5 → r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) [runDecoded, copyBody, copyCycle, insn, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.Width.store, reg_put, reg_advance, reg_write, pc_put, pc_write,
      pc_advance, memory_write, BitVec.add_assoc]
  · bv_omega
  · intro r h1 h2 h3 h4
    by_cases z : r = 0#5
    · subst r
      exact (reg_zero s).symm
    · simp [z, h1, h2, h3, h4]

private theorem branch_effect (s : CPU) :
    let t := copyBranch.step s
    t = {s with pc := (if s.reg 7#5 = 0#64 then s.pc + 4#64 else s.pc - 14#64)} := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp [copyBranch, insn, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, zero, CPU.advance]
  split <;> try simp_all <;> bv_omega

private theorem cycle_exec (s : CPU) : runDecoded copyCycle s = copyBranch.step (runDecoded copyBody s) := by
  change runDecoded (copyBody ++ [copyBranch]) s = _
  rw [Crypto.AES128CTR.RISCV64.run_append]
  rfl

attribute [local irreducible] runDecoded copyBody copyBranch

theorem copy_cycle (s : CPU) : CycleResult s (runDecoded copyCycle s) := by
  obtain ⟨pc, src, dst, count, mem, regs⟩ := body_effect s
  rw [cycle_exec, branch_effect]
  refine ⟨?_, src, dst, count, mem, regs⟩
  change (if (runDecoded copyBody s).reg 7#5 = 0#64 then (runDecoded copyBody s).pc + 4#64
    else (runDecoded copyBody s).pc - 14#64) = (if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc)
  rw [count, pc]
  by_cases last : s.reg 7#5 = 1#64
  · simp [last, BitVec.add_assoc]
  · have nonzero : s.reg 7#5 - 1#64 ≠ 0#64 := by bv_omega
    simp only [if_neg nonzero, if_neg last]
    bv_omega

def copyLoop (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => runDecoded copyCycle (copyLoop s n)

structure LoopResult (s t : CPU) (n : Nat) : Prop where
  pc : t.pc = (if n = 36 then s.pc + 18#64 else s.pc)
  source : t.reg 29 = s.reg 29 + BitVec.ofNat 64 (8 * n)
  destination : t.reg 30 = s.reg 30 + BitVec.ofNat 64 (8 * n)
  count : t.reg 7 = BitVec.ofNat 64 (36 - n)
  memory : t.mem = copyWords s.mem (s.reg 30) (s.reg 29) n
  registers : ∀ r : Reg, r ≠ 7 → r ≠ 28 → r ≠ 29 → r ≠ 30 → t.reg r = s.reg r

theorem copy_loop (s : CPU) (count : s.reg 7 = 36#64)
    (src : (copiedRegion (s.reg 29) 36).Valid) (dst : (copiedRegion (s.reg 30) 36).Valid)
    (apart : (copiedRegion (s.reg 30) 36).Disjoint (copiedRegion (s.reg 29) 36))
    (n : Nat) (within : n ≤ 36) :
    LoopResult s (copyLoop s n) n := by
  induction n with
  | zero =>
    constructor <;> simp [copyLoop, copyWords, Crypto.HMACSHA256.ARM64.writeWords]
    exact count
  | succ n ih =>
    let a := copyLoop s n
    have before := ih (by omega)
    have step := copy_cycle a
    have data := source_word s.mem (s.reg 30) (s.reg 29) n n 36 dst src (.inr apart) (by omega) (by omega)
    have branch : a.reg 7 = 1#64 ↔ n + 1 = 36 := by
      rw [before.count]
      constructor
      · intro h
        have eq := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at eq
        have low : 36 - n < 2^64 := by omega
        rw [Nat.mod_eq_of_lt low] at eq
        change 36 - n = 1 at eq
        omega
      · intro h
        rw [show 36 - n = 1 by omega]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 =>
      (step.registers r h1 h2 h3 h4).trans (before.registers r h1 h2 h3 h4)⟩
    · rw [copyLoop, step.pc, before.pc, if_neg (show n ≠ 36 by omega)]
      simp only [branch]
    · rw [copyLoop, step.source, before.source, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · rw [copyLoop, step.destination, before.destination, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · rw [copyLoop, step.count, before.count]
      rw [show 36 - n = 36 - (n+1) + 1 by omega, BitVec.ofNat_add]
      have one : BitVec.ofNat 64 1 = 1#64 := rfl
      rw [one]
      bv_omega
    · rw [copyLoop, step.memory, before.destination, before.source, before.memory, data]
      rfl

#print axioms copy_fragments
#print axioms copy_args
#print axioms copy_cycle
#print axioms copy_loop

end Crypto.BlsG2Decode.RISCV64

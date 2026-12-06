import Proofs.SHA512OneShot.RISCV64FinalizeControl
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op scalar execute decodeChunk)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.SHA512SeedImage.RISCV64 (final)

def clearSetup : List Op := [scalar (.addi 5 0 0#64) 2, scalar (.addi 6 0 112#64) 4]
def clearWord : List Op :=
  [scalar (.add 7 18 5) 4, scalar (.store .double 0 7 0#64) 4,
    scalar (.addi 5 5 8#64) 2, scalar (.branch .ltu 5 6 (-10#64)) 4]

theorem clear_decoded :
    ((final.drop 37).take 2).mapM decodeChunk = some clearSetup ∧
    ((final.drop 39).take 4).mapM decodeChunk = some clearWord := by decide +kernel

private theorem clearSetup_effect (s : CPU) :
    execute clearSetup s = (((s.advance 6).put 5#5 0#64).put 6#5 112#64) := by
  simp (config := {decide := true}) [clearSetup, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem clearWord_effect (s : CPU) (i : Fin 14)
    (cursor : s.reg 5#5 = BitVec.ofNat 64 (8 * i.val)) (limit : s.reg 6#5 = 112#64) :
    let out := execute clearWord s
    out.pc = s.pc + (if i.val + 1 = 14 then 14#64 else 0#64) ∧
    out.reg 5#5 = BitVec.ofNat 64 (8 * (i.val + 1)) ∧
    out.mem = s.mem.write64 (s.reg 18#5 + BitVec.ofNat 64 (8 * i.val)) 0#64 ∧
    (∀ r : Reg, r ≠ 5#5 → r ≠ 7#5 → out.reg r = s.reg r) := by
  let a := s.reg 18#5 + BitVec.ofNat 64 (8 * i.val)
  let after := (((s.advance 10).put 7#5 a).write (s.mem.write64 a 0#64)).put 5#5
    (BitVec.ofNat 64 (8 * (i.val + 1)))
  have step : execute (clearWord.take 3) s = after := by
    have pos : s.regs[5] = _ := cursor
    simp (config := {decide := true}) [clearWord, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg,
      CPU.advance, CPU.put, CPU.write, Crypto.RISCV64.Width.store, after, a, pos, BitVec.add_assoc,
      Nat.mul_succ, BitVec.ofNat_add]
  have taken : Branch.taken .ltu (BitVec.ofNat 64 (8 * (i.val + 1))) 112#64 =
      (i.val + 1 != 14) := by
    have table : ∀ j : Fin 14, Branch.taken .ltu (BitVec.ofNat 64 (8 * (j.val + 1))) 112#64 =
        (j.val + 1 != 14) := by decide +kernel
    exact table i
  have effect : execute clearWord s = {after with pc := after.pc + (if i.val + 1 = 14 then 4#64 else -10#64)} := by
    have shape : execute clearWord s =
        (scalar (.branch .ltu 5 6 (-10#64)) 4).step (execute (clearWord.take 3) s) := rfl
    rw [shape, step]
    have idx : after.reg 5#5 = BitVec.ofNat 64 (8 * (i.val + 1)) := by simp [after]
    have lim : after.reg 6#5 = 112#64 := by simp (config := {decide := true}) [after, limit]
    change (if Branch.taken .ltu (after.reg 5#5) (after.reg 6#5) = true then
      {after with pc := after.pc + (-10#64)} else after.advance 4) = _
    rw [idx, lim, taken]
    by_cases last : i.val + 1 = 14
    · simp [last, CPU.advance]
    · simp [last, show i.val ≠ 13 by omega, CPU.advance]
  rw [effect]
  refine ⟨?_, ?_, rfl, ?_⟩
  · by_cases last : i.val + 1 = 14 <;> simp [last, after, CPU.advance, CPU.put, CPU.write, BitVec.add_assoc]
  · change after.reg 5#5 = _
    simp [after]
  · intro r first second
    change after.reg r = s.reg r
    unfold after
    rw [Crypto.RISCV64.reg_put, if_neg first]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, if_neg second]
      split
      · rename_i zero
        rw [zero, Crypto.RISCV64.reg_zero]
      · exact Crypto.RISCV64.reg_advance _ _ _

def clearPrefix (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute clearWord (clearPrefix s n)

structure ClearPrefix (s out : CPU) (n : Nat) : Prop where
  cursor : out.pc = s.pc + (if n = 14 then 14#64 else 0#64)
  index : out.reg 5#5 = BitVec.ofNat 64 (8 * n)
  memory : out.mem = writeWords s.mem (s.reg 18#5) (fun _ => 0#64) n
  regs : ∀ r : Reg, r ≠ 5#5 → r ≠ 7#5 → out.reg r = s.reg r

set_option maxRecDepth 8192 in
theorem clearPrefix_effect (s : CPU) (index : s.reg 5#5 = 0#64) (limit : s.reg 6#5 = 112#64)
    (n : Nat) (fit : n ≤ 14) : ClearPrefix s (clearPrefix s n) n := by
  induction n with
  | zero => exact ⟨by simp [clearPrefix], index, rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    have before := ih (by omega)
    let mid := clearPrefix s n
    have maxReached : n ≠ 14 := by omega
    have step := clearWord_effect mid ⟨n, by omega⟩ before.index
      ((before.regs 6#5 (by decide) (by decide)).trans limit)
    change ClearPrefix s (execute clearWord mid) (n + 1)
    refine ⟨?_, step.2.1, ?_, fun r a b => (step.2.2.2 r a b).trans (before.regs r a b)⟩
    · rw [step.1, show mid.pc = _ from before.cursor, if_neg maxReached, BitVec.add_zero]
    · rw [step.2.2.1, show mid.mem = _ from before.memory, before.regs 18#5 (by decide) (by decide)]
      rfl

theorem clearSecondBlock (s : CPU) :
    let out := clearPrefix (execute clearSetup s) 14
    out.pc = s.pc + 20#64 ∧ out.mem = writeWords s.mem (s.reg 18#5) (fun _ => 0#64) 14 := by
  have first := clearSetup_effect s
  have progress := clearPrefix_effect (execute clearSetup s)
    (by rw [first]; simp (config := {decide := true}))
    (by rw [first]; simp (config := {decide := true})) 14 (by decide)
  refine ⟨?_, ?_⟩
  · rw [progress.cursor, first]
    simp [CPU.advance, CPU.put, BitVec.add_assoc]
  · rw [progress.memory, first]
    simp (config := {decide := true}) [CPU.advance, CPU.put, CPU.reg]

theorem clearSecondBlock_keeps (s : CPU) (r : Reg)
    (index : r ≠ 5#5) (limit : r ≠ 6#5) (temp : r ≠ 7#5) :
    (clearPrefix (execute clearSetup s) 14).reg r = s.reg r := by
  have first := clearSetup_effect s
  have progress := clearPrefix_effect (execute clearSetup s)
    (by rw [first]; simp (config := {decide := true}))
    (by rw [first]; simp (config := {decide := true})) 14 (by decide)
  rw [progress.regs r index temp, first]
  rw [Crypto.RISCV64.reg_put, if_neg limit]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rw [Crypto.RISCV64.reg_put, if_neg index]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · exact Crypto.RISCV64.reg_advance _ _ _

end Crypto.SHA512OneShot.RISCV64

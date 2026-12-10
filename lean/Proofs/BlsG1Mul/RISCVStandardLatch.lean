import Proofs.BlsG1Mul.RISCVStandardBlocks

namespace Crypto.BlsG1Mul.Standard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

set_option maxRecDepth 8000

private def decrement : Op := scalar (.addi 19#5 19#5 (-1#64)) 2

private def branch : Op := .core (.branchNonnegative 19#5 (-112#64))

private theorem latch_shape : latch = [decrement, branch] := by decide +kernel

private theorem guard (i : Fin 256) :
    decide (0 ≤ (BitVec.ofNat 64 i.val - 1#64).toInt) = decide (0 < i.val) := by
  revert i
  decide +kernel

private theorem decrement_step (s : CPU) :
    decrement.step s = (s.advance 2).put 19#5 (s.reg 19#5 - 1#64) := by
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem latch_effect (s : CPU) (i : Fin 256) (counter : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    let t := execute latch s
    t.pc = (if 0 < i.val then s.pc - 110#64 else s.pc + 6#64) ∧
    t.reg 19#5 = s.reg 19#5 - 1#64 ∧ t.mem = s.mem ∧
    ∀ r, r ≠ 19#5 → t.reg r = s.reg r := by
  rw [latch_shape]
  let next := decrement.step s
  have index : next.reg 19#5 = s.reg 19#5 - 1#64 := by
    change (decrement.step s).reg 19#5 = _
    rw [decrement_step]
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  have position : next.pc = s.pc + 2#64 := by
    change (decrement.step s).pc = _
    rw [decrement_step]
    rfl
  have memory : next.mem = s.mem := by
    change (decrement.step s).mem = _
    rw [decrement_step]
    rfl
  have preserved (r) (different : r ≠ 19#5) : next.reg r = s.reg r := by
    change (decrement.step s).reg r = _
    rw [decrement_step]
    simp only [Crypto.RISCV64.reg_put, if_neg different, Crypto.RISCV64.reg_advance]
    split
    · next zero => subst r; exact (Crypto.RISCV64.reg_zero s).symm
    · rfl
  have control : (0 ≤ (next.reg 19#5).toInt) ↔ 0 < i.val := by
    rw [index, counter]
    exact decide_eq_decide.mp (guard i)
  have stepped :
      execute [decrement, branch] s =
        if 0 < i.val then {next with pc := next.pc + (-112#64)} else next.advance 4 := by
    change (if 0 ≤ (next.reg 19#5).toInt then {next with pc := next.pc + (-112#64)}
      else next.advance 4) = _
    by_cases yes : 0 < i.val
    · rw [if_pos yes, if_pos (control.mpr yes)]
    · rw [if_neg yes, if_neg (fun h => yes (control.mp h))]
  have state (t : CPU) (regs : t.regs = next.regs) (mem : t.mem = next.mem)
      (pc : t.pc = if 0 < i.val then s.pc - 110#64 else s.pc + 6#64) :
      t.pc = (if 0 < i.val then s.pc - 110#64 else s.pc + 6#64) ∧
      t.reg 19#5 = s.reg 19#5 - 1#64 ∧ t.mem = s.mem ∧
      ∀ r, r ≠ 19#5 → t.reg r = s.reg r := by
    have same (r) : t.reg r = next.reg r := by simp only [Crypto.RISCV64.CPU.reg, regs]
    exact ⟨pc, (same _).trans index, mem.trans memory, fun r h => (same r).trans (preserved r h)⟩
  change (execute [decrement, branch] s).pc = _ ∧ _ ∧ _ ∧ _
  rw [stepped]
  by_cases more : 0 < i.val
  · rw [if_pos more]
    refine state {next with pc := next.pc + (-112#64)} rfl rfl ?_
    rw [if_pos more]
    change next.pc + (-112#64) = s.pc - 110#64
    rw [position, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  · rw [if_neg more]
    refine state (next.advance 4) rfl rfl ?_
    rw [if_neg more]
    change next.pc + 4#64 = s.pc + 6#64
    rw [position, BitVec.add_assoc]
    rfl

theorem latch_grants (s : CPU) :
    Crypto.X25519.Invert.RISCV64.DataGrants latch s := by
  simp (config := {decide := true}) [latch_shape, decrement, branch,
    Crypto.X25519.Invert.RISCV64.DataGrants, Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.scalar, Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses]

theorem latch_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 188#64) :
    Crypto.RISCV64.Linked.Replay (imagesAt entry) s
      (Crypto.X25519.Invert.RISCV64.observations latch s) (execute latch s) :=
  Crypto.RISCV64.Linked.fragment_replay
    (checked_blocks entry).2.2.2.2.2.2.2.2.1 pc loaded executable (latch_grants s)

theorem latch_public (s t : CPU) (pc : s.pc = t.pc) :
    Crypto.X25519.Invert.RISCV64.observations latch s =
      Crypto.X25519.Invert.RISCV64.observations latch t := by
  simp (config := {decide := true}) [latch_shape, decrement, branch,
    Crypto.X25519.Invert.RISCV64.observations, Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.scalar, Op.accesses, Op.step, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, pc]

#print axioms latch_replay
#print axioms latch_public
#print axioms latch_effect
end Crypto.BlsG1Mul.Standard.RISCV64

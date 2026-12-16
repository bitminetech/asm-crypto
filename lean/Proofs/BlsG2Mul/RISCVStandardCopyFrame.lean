import Proofs.BlsG2Mul.RISCVStandardCopyState

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem reg_other (s : CPU) (r d : Reg) (v : Crypto.RISCV64.Addr) (away : r ≠ d) :
    (s.put d v).reg r = s.reg r := by
  rw [Crypto.RISCV64.reg_put]
  split
  · rename_i h
    subst r
    exact (Crypto.RISCV64.reg_zero s).symm
  · simp [away]

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  unfold execute
  exact List.foldl_append

theorem copy_run (s : CPU) :
    execute roundCopy s =
      execute copyBranch (execute copyAdvance (execute copyTransfer s)) := by
  rw [copy_split, control_split]
  simp only [execute_append]

private theorem transfer_reg (s : CPU) (r : Reg) (away : r ≠ 28#5) :
    (execute copyTransfer s).reg r = s.reg r := by
  rw [transfer_effect]
  change (s.put 28#5 (s.mem.read64 (s.reg 29#5))).reg r = _
  exact reg_other _ _ _ _ away

private theorem advance_frame (s : CPU) (r : Reg)
    (a : r ≠ 29#5) (b : r ≠ 30#5) (c : r ≠ 7#5) :
    (execute copyAdvance s).reg r = s.reg r := by
  rw [copy_advance_effect]
  change (((s.put 29#5 _).put 30#5 _).put 7#5 _).reg r = _
  rw [reg_other _ _ _ _ c, reg_other _ _ _ _ b, reg_other _ _ _ _ a]

private theorem branch_frame (s : CPU) (r : Reg) :
    (execute copyBranch s).reg r = s.reg r := by
  rw [copy_branch_effect]
  split <;> rfl

theorem copy_frame (s : CPU) (r : Reg)
    (a : r ≠ 28#5) (b : r ≠ 29#5) (c : r ≠ 30#5) (d : r ≠ 7#5) :
    (execute roundCopy s).reg r = s.reg r := by
  rw [copy_run, branch_frame, advance_frame _ _ b c d]
  exact transfer_reg s r a

theorem copy_pointers (s : CPU) :
    let t := execute roundCopy s
    t.reg 29#5 = s.reg 29#5 + 8#64 ∧
    t.reg 30#5 = s.reg 30#5 + 8#64 ∧
    t.reg 7#5 = s.reg 7#5 - 1#64 := by
  let m := execute copyTransfer s
  have tr (r : Reg) (away : r ≠ 28#5) : m.reg r = s.reg r := transfer_reg s r away
  have av : (execute copyAdvance m).reg 29#5 = m.reg 29#5 + 8#64 ∧
      (execute copyAdvance m).reg 30#5 = m.reg 30#5 + 8#64 ∧
      (execute copyAdvance m).reg 7#5 = m.reg 7#5 - 1#64 := by
    rw [copy_advance_effect]
    let t := ((m.put 29#5 (m.reg 29#5 + 8#64)).put 30#5 (m.reg 30#5 + 8#64)).put
      7#5 (m.reg 7#5 - 1#64)
    change t.reg 29#5 = _ ∧ t.reg 30#5 = _ ∧ t.reg 7#5 = _
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put]
  change (execute roundCopy s).reg 29#5 = _ ∧ _
  rw [copy_run, branch_frame, branch_frame, branch_frame]
  exact ⟨av.1.trans (congrArg (· + 8#64) (tr 29#5 (by decide))),
    av.2.1.trans (congrArg (· + 8#64) (tr 30#5 (by decide))),
    av.2.2.trans (congrArg (· - 1#64) (tr 7#5 (by decide)))⟩

theorem copy_pc (s : CPU) :
    (execute roundCopy s).pc = if s.reg 7#5 - 1#64 != 0#64 then s.pc else s.pc + 18#64 := by
  let m := execute copyTransfer s
  let n := execute copyAdvance m
  have mp : m.pc = s.pc + 8#64 := by rw [show m = execute copyTransfer s from rfl, transfer_effect]
  have np : n.pc = m.pc + 6#64 := by rw [show n = execute copyAdvance m from rfl, copy_advance_effect]
  have nc : n.reg 7#5 = s.reg 7#5 - 1#64 := by
    rw [show n = execute copyAdvance m from rfl, copy_advance_effect]
    let t := ((m.put 29#5 (m.reg 29#5 + 8#64)).put 30#5 (m.reg 30#5 + 8#64)).put
      7#5 (m.reg 7#5 - 1#64)
    change t.reg 7#5 = _
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put]
    exact transfer_reg s 7#5 (by decide)
  rw [copy_run]
  change (execute copyBranch n).pc = _
  rw [copy_branch_effect, nc]
  split <;> simp only
  · rw [np, mp]
    bv_omega
  · rw [np, mp]
    bv_omega

#print axioms copy_frame
#print axioms copy_pointers
#print axioms copy_pc
end Crypto.BlsG2Mul.Standard.RISCV64

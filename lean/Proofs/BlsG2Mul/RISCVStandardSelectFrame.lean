import Proofs.BlsG2Mul.RISCVStandardSelectStep

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute)

set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem reg_put_other (s : CPU) (r d : Reg) (v : Crypto.RISCV64.Addr) (away : r ≠ d) :
    (s.put d v).reg r = s.reg r := by
  rw [Crypto.RISCV64.reg_put]
  split
  · rename_i h
    subst r
    exact (Crypto.RISCV64.reg_zero s).symm
  · simp [away]

private theorem mixed_frame (s : CPU) (r : Reg) (six : r ≠ 6#5) (seven : r ≠ 7#5) :
    (mixedState s).reg r = s.reg r := by
  let t := loadedState s
  have h := mix_effect t
  change (execute selectMix t).reg r = _
  rw [h]
  change ((t.put 7#5 _).put 6#5 _).reg r = _
  rw [reg_put_other _ _ _ _ six, reg_put_other _ _ _ _ seven]
  have hl := loads_effect s
  change (execute selectLoads s).reg r = _
  rw [hl]
  change ((s.put 6#5 _).put 7#5 _).reg r = _
  rw [reg_put_other _ _ _ _ seven, reg_put_other _ _ _ _ six]

private theorem store_reg (s : CPU) (r : Reg) :
    (execute selectStore s).reg r = s.reg r := by
  rw [store_effect]
  change (s.write (s.mem.write64 (s.reg 28#5) (s.reg 6#5))).reg r = s.reg r
  exact Crypto.RISCV64.reg_write s _ r

private theorem branch_frame (s : CPU) (r : Reg) :
    (execute selectBranch s).reg r = s.reg r := by
  rw [branch_effect]
  split <;> rfl

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  unfold execute
  exact List.foldl_append

private theorem split_run (s : CPU) :
    execute selectRound s =
      execute selectBranch (execute selectAdvance (execute selectStore (mixedState s))) := by
  rw [select_split]
  simp only [execute_append, mixedState, loadedState]

private theorem advance_values (s : CPU) :
    let t := execute selectAdvance s
    t.reg 28#5 = s.reg 28#5 + 8#64 ∧
    t.reg 29#5 = s.reg 29#5 + 8#64 ∧
    t.reg 30#5 = s.reg 30#5 - 1#64 ∧ t.reg 5#5 = s.reg 5#5 := by
  rw [advance_effect]
  let t := ((s.put 28#5 (s.reg 28#5 + 8#64)).put 29#5 (s.reg 29#5 + 8#64)).put
    30#5 (s.reg 30#5 - 1#64)
  change t.reg 28#5 = _ ∧ t.reg 29#5 = _ ∧ t.reg 30#5 = _ ∧ t.reg 5#5 = _
  simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put]

theorem round_pointers (s : CPU) :
    let t := execute selectRound s
    t.reg 28#5 = s.reg 28#5 + 8#64 ∧
    t.reg 29#5 = s.reg 29#5 + 8#64 ∧
    t.reg 30#5 = s.reg 30#5 - 1#64 ∧ t.reg 5#5 = s.reg 5#5 := by
  let mid := execute selectStore (mixedState s)
  let fin := execute selectAdvance mid
  have a := advance_values mid
  have h (r : Reg) (six : r ≠ 6#5) (seven : r ≠ 7#5) : mid.reg r = s.reg r :=
    (store_reg (mixedState s) r).trans (mixed_frame s r six seven)
  change (execute selectRound s).reg 28#5 = _ ∧ _
  rw [split_run]
  change (execute selectBranch fin).reg 28#5 = _ ∧ _
  rw [branch_frame, branch_frame, branch_frame, branch_frame]
  exact ⟨a.1.trans (congrArg (· + 8#64) (h 28#5 (by decide) (by decide))),
    a.2.1.trans (congrArg (· + 8#64) (h 29#5 (by decide) (by decide))),
    a.2.2.1.trans (congrArg (· - 1#64) (h 30#5 (by decide) (by decide))),
    a.2.2.2.trans (h 5#5 (by decide) (by decide))⟩

private theorem advance_frame (s : CPU) (r : Reg)
    (a : r ≠ 28#5) (b : r ≠ 29#5) (c : r ≠ 30#5) :
    (execute selectAdvance s).reg r = s.reg r := by
  rw [advance_effect]
  change (((s.put 28#5 _).put 29#5 _).put 30#5 _).reg r = _
  rw [reg_put_other _ _ _ _ c, reg_put_other _ _ _ _ b, reg_put_other _ _ _ _ a]

theorem round_frame (s : CPU) (r : Reg)
    (a : r ≠ 6#5) (b : r ≠ 7#5) (c : r ≠ 28#5) (d : r ≠ 29#5) (e : r ≠ 30#5) :
    (execute selectRound s).reg r = s.reg r := by
  rw [split_run, branch_frame, advance_frame _ _ c d e, store_reg]
  exact mixed_frame s r a b

theorem round_pc (s : CPU) :
    (execute selectRound s).pc =
      if s.reg 30#5 - 1#64 != 0#64 then s.pc else s.pc + 34#64 := by
  let a := loadedState s
  let b := mixedState s
  let c := execute selectStore b
  let d := execute selectAdvance c
  have apc : a.pc = s.pc + 8#64 := by
    change (execute selectLoads s).pc = _
    rw [loads_effect]
  have bpc : b.pc = a.pc + 12#64 := by
    change (execute selectMix a).pc = _
    rw [mix_effect]
  have cpc : c.pc = b.pc + 4#64 := by
    change (execute selectStore b).pc = _
    rw [store_effect]
  have dpc : d.pc = c.pc + 6#64 := by
    change (execute selectAdvance c).pc = _
    rw [advance_effect]
  have dcounter : d.reg 30#5 = s.reg 30#5 - 1#64 := by
    have av := (advance_values c).2.2.1
    exact av.trans (congrArg (· - 1#64)
      ((store_reg b 30#5).trans (mixed_frame s 30#5 (by decide) (by decide))))
  rw [split_run]
  change (execute selectBranch d).pc = _
  rw [branch_effect, dcounter]
  split <;> simp only
  · rw [dpc, cpc, bpc, apc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    simp
  · rw [dpc, cpc, bpc, apc]
    simp only [BitVec.add_assoc]
    rfl

#print axioms round_pc
#print axioms round_frame
#print axioms round_pointers
#print axioms mixed_frame
#print axioms store_reg
#print axioms branch_frame
end Crypto.BlsG2Mul.Standard.RISCV64

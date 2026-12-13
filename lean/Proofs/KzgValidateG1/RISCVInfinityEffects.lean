import Proofs.KzgValidateG1.RISCVGeometry

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.KzgValidateG1.Image (riscvOneDelta)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem copy_setup (y : Bool) (base : Addr) (s : CPU)
    (pc : s.pc = base + (if y then 142#64 else 108#64)) :
    run (copySetup y) s =
      (((s.advance (if y then 18 else 16)).put 29#5 (oneBase base)).put 30#5
        (s.reg 18#5 + (if y then 48#64 else 0#64))).put 7#5 6#64 := by
  cases y <;>
    simp (config := {decide := true}) [copySetup, run, scalar, Operation.step,
      Crypto.BlsFp6Mul.RISCV64.move, Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, oneBase, riscvOneDelta, pc, BitVec.add_assoc,
      Crypto.RISCV64.reg_zero]
  all_goals simp [CPU.put, CPU.advance, BitVec.add_assoc]

theorem zero_setup (s : CPU) :
    run zeroSetup s =
      ((s.advance 6).put 30#5 (s.reg 18#5 + 96#64)).put 7#5 6#64 := by
  simp (config := {decide := true}) [zeroSetup, run, scalar, Operation.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_zero]
  simp [CPU.put, CPU.advance, BitVec.add_assoc]

private theorem lastIteration (counter : Addr) : (counter + (-1#64) = 0#64) ↔ counter = 1#64 := by
  bv_omega

structure CopyIteration (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if s.reg 7#5 = 1#64 then 18#64 else 0#64)
  memory : t.mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5))
  source : t.reg 29#5 = s.reg 29#5 + 8#64
  dest : t.reg 30#5 = s.reg 30#5 + 8#64
  remain : t.reg 7#5 = s.reg 7#5 - 1#64
  kept : ∀ r, r ≠ 7#5 → r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r

theorem copy_iteration (s : CPU) : CopyIteration s (run copyIteration s) := by
  simp (config := {decide := true}) only [copyIteration, run, List.foldl_cons, List.foldl_nil, scalar,
    Operation.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    Crypto.RISCV64.Branch.taken]
  simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.reg_zero, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_write,
    Crypto.RISCV64.pc_advance, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_write,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.reg_write, BitVec.add_zero, BitVec.ofNat_eq_ofNat, if_false, if_true]
  have check : ((s.reg 7#5 + (-1#64)) != 0#64) = true ↔ s.reg 7#5 ≠ 1#64 := by
    rw [bne_iff_ne]
    exact not_congr (lastIteration (s.reg 7#5))
  split <;> rename_i h
  · have ne : s.reg 7#5 ≠ 1#64 := check.mp h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (config := {decide := true}) [ne, BitVec.add_assoc]
    · simp [BitVec.ofNat_eq_ofNat]
      try exact congrArg (s.mem.write64 (s.reg 30#5)) (Crypto.RISCV64.reg_zero s)
    · simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, CPU.write]
    · simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, CPU.write]
    · simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.sub_eq_add_neg]
    · intro r r7 r28 r29 r30
      have h7 : r.toNat ≠ 7 := fun h => r7 (BitVec.eq_of_toNat_eq h)
      have h28 : r.toNat ≠ 28 := fun h => r28 (BitVec.eq_of_toNat_eq h)
      have h29 : r.toNat ≠ 29 := fun h => r29 (BitVec.eq_of_toNat_eq h)
      have h30 : r.toNat ≠ 30 := fun h => r30 (BitVec.eq_of_toNat_eq h)
      simp [CPU.reg, CPU.put, CPU.advance, CPU.write, Vector.getElem_set, Ne.symm h7, Ne.symm h28, Ne.symm h29, Ne.symm h30]
  · have eq : s.reg 7#5 = 1#64 := by
      by_contra absent
      exact h (check.mpr absent)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (config := {decide := true}) [eq, BitVec.add_assoc]
    · simp [BitVec.ofNat_eq_ofNat]
      try exact congrArg (s.mem.write64 (s.reg 30#5)) (Crypto.RISCV64.reg_zero s)
    · simp (config := {decide := true})
    · simp (config := {decide := true})
    · simp (config := {decide := true}) [BitVec.sub_eq_add_neg]
    · intro r r7 r28 r29 r30
      have h7 : r.toNat ≠ 7 := fun h => r7 (BitVec.eq_of_toNat_eq h)
      have h28 : r.toNat ≠ 28 := fun h => r28 (BitVec.eq_of_toNat_eq h)
      have h29 : r.toNat ≠ 29 := fun h => r29 (BitVec.eq_of_toNat_eq h)
      have h30 : r.toNat ≠ 30 := fun h => r30 (BitVec.eq_of_toNat_eq h)
      simp [CPU.reg, CPU.put, CPU.advance, CPU.write, Vector.getElem_set, Ne.symm h7, Ne.symm h28, Ne.symm h29, Ne.symm h30]

structure ZeroIteration (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if s.reg 7#5 = 1#64 then 12#64 else 0#64)
  memory : t.mem = s.mem.write64 (s.reg 30#5) 0#64
  dest : t.reg 30#5 = s.reg 30#5 + 8#64
  remain : t.reg 7#5 = s.reg 7#5 - 1#64
  kept : ∀ r, r ≠ 7#5 → r ≠ 30#5 → t.reg r = s.reg r

theorem zero_iteration (s : CPU) : ZeroIteration s (run zeroIteration s) := by
  simp (config := {decide := true}) only [zeroIteration, run, List.foldl_cons, List.foldl_nil, scalar,
    Operation.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, Crypto.RISCV64.Branch.taken]
  simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.reg_zero, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_write,
    Crypto.RISCV64.pc_advance, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_write,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.reg_write, BitVec.add_zero, BitVec.ofNat_eq_ofNat, if_false, if_true]
  have check : ((s.reg 7#5 + (-1#64)) != 0#64) = true ↔ s.reg 7#5 ≠ 1#64 := by
    rw [bne_iff_ne]
    exact not_congr (lastIteration (s.reg 7#5))
  split <;> rename_i h
  · have ne : s.reg 7#5 ≠ 1#64 := check.mp h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp (config := {decide := true}) [ne, BitVec.add_assoc]
    · simp [BitVec.ofNat_eq_ofNat]
      try exact congrArg (s.mem.write64 (s.reg 30#5)) (Crypto.RISCV64.reg_zero s)
    · simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, CPU.write]
    · simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.sub_eq_add_neg]
    · intro r r7 r30
      have h7 : r.toNat ≠ 7 := fun h => r7 (BitVec.eq_of_toNat_eq h)
      have h30 : r.toNat ≠ 30 := fun h => r30 (BitVec.eq_of_toNat_eq h)
      simp [CPU.reg, CPU.put, CPU.advance, CPU.write, Vector.getElem_set, Ne.symm h7, Ne.symm h30]
  · have eq : s.reg 7#5 = 1#64 := by
      by_contra absent
      exact h (check.mpr absent)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp (config := {decide := true}) [eq, BitVec.add_assoc]
    · simp [BitVec.ofNat_eq_ofNat]
      try exact congrArg (s.mem.write64 (s.reg 30#5)) (Crypto.RISCV64.reg_zero s)
    · simp (config := {decide := true})
    · simp (config := {decide := true}) [BitVec.sub_eq_add_neg]
    · intro r r7 r30
      have h7 : r.toNat ≠ 7 := fun h => r7 (BitVec.eq_of_toNat_eq h)
      have h30 : r.toNat ≠ 30 := fun h => r30 (BitVec.eq_of_toNat_eq h)
      simp [CPU.reg, CPU.put, CPU.advance, CPU.write, Vector.getElem_set, Ne.symm h7, Ne.symm h30]

#print axioms copy_setup
#print axioms zero_setup
#print axioms copy_iteration
#print axioms zero_iteration

end Crypto.KzgValidateG1.RISCV64

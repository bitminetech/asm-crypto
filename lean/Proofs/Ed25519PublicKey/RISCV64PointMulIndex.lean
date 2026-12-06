import Proofs.Ed25519PublicKey.RISCV64PointMulOutside

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Instruction reg_advance reg_put)
open Crypto.Poly1305.RISCV64 (execute Op)

private theorem double_args_index (s : CPU) : (doubleEntry s).reg 18#5 = s.reg 18#5 := by
  simp (config := {decide := true}) [doubleEntry, pointDoubleCall, execute, Op.step,
    Crypto.SHA512Block.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem add_args_index (s : CPU) : (addEntry s).reg 18#5 = s.reg 18#5 := by
  simp (config := {decide := true}) [addEntry, pointAddCall, execute, Op.step,
    Crypto.SHA512Block.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem mulAdded_index_of_calls (s : CPU)
    (beforeDouble : PointCoreInput .doubling (doubleEntry s))
    (doubleFrame : PointCoreSaved .doubling (doubleEntry s))
    (beforeAdd : PointCoreInput .addition (addEntry (mulDoubled s)))
    (addFrame : PointCoreSaved .addition (addEntry (mulDoubled s))) :
    (mulAdded s).reg 18#5 = s.reg 18#5 := by
  have doubled := (pointCore_abi .doubling (doubleEntry s) beforeDouble doubleFrame).regs ⟨3, by decide⟩
  have added := (pointCore_abi .addition (addEntry (mulDoubled s)) beforeAdd addFrame).regs ⟨3, by decide⟩
  exact added.trans ((add_args_index (mulDoubled s)).trans (doubled.trans (double_args_index s)))

theorem mulAdded_index (s : CPU) (inv : PointMulIterationGeometry s) :
    (mulAdded s).reg 18#5 = s.reg 18#5 :=
  mulAdded_index_of_calls s inv.beforeDouble inv.doubleFrame inv.beforeAdd inv.addFrame

private theorem selected_index (s : CPU) (n : Nat) : (selectLoop s n).reg 18#5 = s.reg 18#5 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (pointSelectWord_keeps (selectLoop s n) 18#5 (by decide) (by decide) (by decide)).trans ih

private theorem branch_keeps_index (s : CPU) :
    ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-82#64)).step s).reg 18#5 = s.reg 18#5 := by
  have branch (c : Prop) [Decidable c] :
      (if c then {s with pc := s.pc + (-82#64)} else s.advance 4).reg 18#5 = s.reg 18#5 := by
    have sameRegs : (if c then {s with pc := s.pc + (-82#64)} else s.advance 4).regs = s.regs := by
      by_cases taken : c
      · rw [if_pos taken]
      · rw [if_neg taken]
        rfl
    unfold CPU.reg
    rw [sameRegs]
  exact branch (0 ≤ (s.reg 18#5).toInt)

private theorem latch_index (s : CPU) : (afterScalarLatch s).reg 18#5 = s.reg 18#5 - 1#64 := by
  have shape : afterScalarLatch s = (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-82#64)).step
      ((s.advance 2).put 18#5 (s.reg 18#5 + (-1#64))) := rfl
  rw [shape, branch_keeps_index, reg_put, if_neg (by decide : (18#5 : BitVec 5) ≠ 0), if_pos rfl,
    BitVec.sub_eq_add_neg]

set_option maxRecDepth 8192 in
theorem mulSelected_index_of_calls (s : CPU)
    (beforeDouble : PointCoreInput .doubling (doubleEntry s))
    (doubleFrame : PointCoreSaved .doubling (doubleEntry s))
    (beforeAdd : PointCoreInput .addition (addEntry (mulDoubled s)))
    (addFrame : PointCoreSaved .addition (addEntry (mulDoubled s))) :
    (mulSelected s).reg 18#5 = s.reg 18#5 :=
  (selected_index (mulMasked s) 16).trans
    ((pointMask_effect (mulAdded s)).index.trans
      (mulAdded_index_of_calls s beforeDouble doubleFrame beforeAdd addFrame))

set_option maxRecDepth 8192 in
theorem mulIteration_index (s : CPU) (inv : PointMulIterationGeometry s) :
    (mulIteration s).reg 18#5 = s.reg 18#5 - 1#64 :=
  (latch_index (mulSelected s)).trans (congrArg (· - 1#64)
    (mulSelected_index_of_calls s inv.beforeDouble inv.doubleFrame inv.beforeAdd inv.addFrame))

private theorem iterateCounter (xs : Nat → CPU) (n : Nat)
    (advance : ∀ i < n, (xs (i+1)).reg 18#5 = (xs i).reg 18#5 - 1#64) :
    (xs n).reg 18#5 = (xs 0).reg 18#5 - BitVec.ofNat 64 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [advance n (by omega), ih (fun i hi => advance i (by omega)), BitVec.sub_sub, BitVec.ofNat_add]

private theorem loopRecurrence (start : CPU) (n : Nat) :
    mulLoop start (n + 1) = mulIteration (mulLoop start n) := rfl

attribute [local irreducible] mulAdded mulIteration

set_option maxRecDepth 8192 in
theorem mulLoop_index (start : CPU) (n : Nat)
    (inv : ∀ i < n, PointMulIterationGeometry (mulLoop start i)) :
    (mulLoop start n).reg 18#5 = start.reg 18#5 - BitVec.ofNat 64 n :=
  iterateCounter (mulLoop start) n (fun i hi =>
    (congrArg (fun s : CPU => s.reg 18#5) (loopRecurrence start i)).trans
      (mulIteration_index (mulLoop start i) (inv i hi)))

set_option maxRecDepth 8192 in
theorem mulRound_index (start : CPU) (i : Fin 256) (initial : start.reg 18#5 = 255#64)
    (inv : ∀ j ≤ i.val, PointMulIterationGeometry (mulLoop start j)) :
    (mulAdded (mulLoop start i.val)).reg 18#5 = BitVec.ofNat 64 (255 - i.val) := by
  rw [mulAdded_index _ (inv i.val (by omega)), mulLoop_index _ _ (fun j hj => inv j (by omega)), initial]
  exact (show ∀ x : Fin 256, 255#64 - BitVec.ofNat 64 x.val = BitVec.ofNat 64 (255 - x.val) by decide +kernel) i

end Crypto.Ed25519.PublicKey.RISCV64

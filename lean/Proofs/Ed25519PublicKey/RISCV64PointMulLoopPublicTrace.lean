import Proofs.Ed25519PublicKey.RISCV64PointMulRoundPublicTrace
import Proofs.Ed25519PublicKey.RISCV64PointMulRegisters
import Proofs.Ed25519PublicKey.RISCV64PointMulIndex

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure MulLoopPublicMatch (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  scalar : s.reg 9#5 = t.reg 9#5
  index : s.reg 18#5 = t.reg 18#5

set_option maxRecDepth 8192 in
private theorem roundMatch {s t : CPU} (gs : PointMulIterationGeometry s) (gt : PointMulIterationGeometry t)
    (same : MulLoopPublicMatch s t) : MulIterationPublicMatch s t := by
  have ds := pointCore_abi .doubling (doubleEntry s) gs.beforeDouble gs.doubleFrame
  have dt := pointCore_abi .doubling (doubleEntry t) gt.beforeDouble gt.doubleFrame
  have addS := pointCore_abi .addition (addEntry (mulDoubled s)) gs.beforeAdd gs.addFrame
  have at_ := pointCore_abi .addition (addEntry (mulDoubled t)) gt.beforeAdd gt.addFrame
  have dsArgs := doubleEntry_args s
  have dtArgs := doubleEntry_args t
  have asArgs := addEntry_args (mulDoubled s)
  have atArgs := addEntry_args (mulDoubled t)
  have dpc : (mulDoubled s).pc = (mulDoubled t).pc :=
    (ds.returns.trans dsArgs.link).trans
      ((congrArg (· + 8#64) same.pc).trans (dt.returns.trans dtArgs.link).symm)
  have dsp : (mulDoubled s).reg 2#5 = (mulDoubled t).reg 2#5 :=
    (ds.stack.trans dsArgs.stack).trans (same.stack.trans (dt.stack.trans dtArgs.stack).symm)
  have apc : (mulAdded s).pc = (mulAdded t).pc :=
    (addS.returns.trans asArgs.link).trans
      ((congrArg (· + 10#64) dpc).trans (at_.returns.trans atArgs.link).symm)
  have asp : (mulAdded s).reg 2#5 = (mulAdded t).reg 2#5 :=
    (addS.stack.trans asArgs.stack).trans (dsp.trans (at_.stack.trans atArgs.stack).symm)
  exact ⟨same.pc, same.stack, dpc, dsp, apc, asp,
    (mulAdded_keeps s gs 9#5 (.inr rfl)).trans (same.scalar.trans (mulAdded_keeps t gt 9#5 (.inr rfl)).symm),
    (mulAdded_index s gs).trans (same.index.trans (mulAdded_index t gt).symm)⟩

set_option maxRecDepth 8192 in
private theorem nextMatch {s t : CPU}
    (ps : PointMulIterationPlacement s) (pt : PointMulIterationPlacement t)
    (gs : PointMulIterationGeometry s) (gt : PointMulIterationGeometry t)
    (same : MulLoopPublicMatch s t) (before : MulIterationPublicMatch s t) :
    MulLoopPublicMatch (mulIteration s) (mulIteration t) := by
  have selectedS := mulSelected_index_of_calls s gs.beforeDouble gs.doubleFrame gs.beforeAdd gs.addFrame
  have selectedT := mulSelected_index_of_calls t gt.beforeDouble gt.doubleFrame gt.beforeAdd gt.addFrame
  have indexT : (mulSelected t).reg 18#5 = BitVec.ofNat 64 gs.index.val :=
    selectedT.trans (same.index.symm.trans (selectedS.symm.trans gs.indexReg))
  have latchS := (scalarLoopLatch_effect (mulSelected s) gs.index gs.indexReg).1
  have latchT := (scalarLoopLatch_effect (mulSelected t) gs.index indexT).1
  have maskPC : (mulMasked s).pc = (mulMasked t).pc :=
    (pointMask_effect (mulAdded s)).pc.trans
      ((congrArg (· + 32#64) before.addPC).trans (pointMask_effect (mulAdded t)).pc.symm)
  have selectedPC := (mulSelected_PC ps).trans
    ((congrArg (· + 30#64) maskPC).trans (mulSelected_PC pt).symm)
  have nextPC : (mulIteration s).pc = (mulIteration t).pc :=
    latchS.trans ((congrArg (· + (if 0 < gs.index.val then -80#64 else 6#64)) selectedPC).trans latchT.symm)
  exact ⟨nextPC,
    (mulIteration_reference s gs).stack.trans (same.stack.trans (mulIteration_reference t gt).stack.symm),
    (mulIteration_keeps s gs 9#5 (.inr rfl)).trans (same.scalar.trans (mulIteration_keeps t gt 9#5 (.inr rfl)).symm),
    (mulIteration_index s gs).trans ((congrArg (· - 1#64) same.index).trans (mulIteration_index t gt).symm)⟩

set_option maxRecDepth 8192 in
theorem mulLoop_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (start : MulLoopPublicMatch s t) (n : Nat)
    (ps : ∀ i < n, PointMulIterationPlacement (mulLoop s i))
    (pt : ∀ i < n, PointMulIterationPlacement (mulLoop t i))
    (gs : ∀ i < n, PointMulIterationGeometry (mulLoop s i))
    (gt : ∀ i < n, PointMulIterationGeometry (mulLoop t i)) :
    ∃ es, BorrowedSailTrace a.protected s es (mulLoop s n) ∧
      BorrowedSailTrace b.protected t es (mulLoop t n) ∧ MulLoopPublicMatch (mulLoop s n) (mulLoop t n) ∧ es.length ≤ n * 262976 := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, start, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, preS, preT, same, preCount⟩ := ih (fun i hi => ps i (by omega)) (fun i hi => pt i (by omega))
      (fun i hi => gs i (by omega)) (fun i hi => gt i (by omega))
    have placedS := ps n (by omega)
    have placedT := pt n (by omega)
    have geomS := gs n (by omega)
    have geomT := gt n (by omega)
    have mid := roundMatch geomS geomT same
    obtain ⟨_, stepS, stepT, stepCount⟩ := mulIteration_sailTracePublic_count placedS placedT
      (rs.preserved preS.permissions) (rt.preserved preT.permissions) mid
    exact ⟨_, preS.append stepS, preT.append stepT, nextMatch placedS placedT geomS geomT same mid,
      by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem mulLoop_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (start : MulLoopPublicMatch s t) (n : Nat)
    (ps : ∀ i < n, PointMulIterationPlacement (mulLoop s i))
    (pt : ∀ i < n, PointMulIterationPlacement (mulLoop t i))
    (gs : ∀ i < n, PointMulIterationGeometry (mulLoop s i))
    (gt : ∀ i < n, PointMulIterationGeometry (mulLoop t i)) :
    ∃ es, BorrowedSailTrace a.protected s es (mulLoop s n) ∧
      BorrowedSailTrace b.protected t es (mulLoop t n) ∧ MulLoopPublicMatch (mulLoop s n) (mulLoop t n) := by
  obtain ⟨es, a', b', endMatch, _⟩ := mulLoop_sailTracePublic_count rs rt start n ps pt gs gt
  exact ⟨es, a', b', endMatch⟩

end Crypto.Ed25519.PublicKey.RISCV64

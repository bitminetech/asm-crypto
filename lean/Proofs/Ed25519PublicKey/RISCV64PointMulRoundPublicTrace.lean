import Proofs.Ed25519PublicKey.RISCV64PointMulCallPublicTrace
import Proofs.Ed25519PublicKey.RISCV64PointMaskPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure MulIterationPublicMatch (s t : CPU) : Prop where
  entryPC : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  doublePC : (mulDoubled s).pc = (mulDoubled t).pc
  doubleStack : (mulDoubled s).reg 2#5 = (mulDoubled t).reg 2#5
  addPC : (mulAdded s).pc = (mulAdded t).pc
  addStack : (mulAdded s).reg 2#5 = (mulAdded t).reg 2#5
  scalar : (mulAdded s).reg 9#5 = (mulAdded t).reg 9#5
  index : (mulAdded s).reg 18#5 = (mulAdded t).reg 18#5

private theorem mulRound_selectSail {s : CPU} {scope : BorrowScope} (place : PointMulIterationPlacement s)
    (rights : ScopedPermissions scope (mulMasked s).mem) :
    BorrowedSailTrace scope.protected (mulMasked s) (selectorEvents (mulMasked s).pc ((mulMasked s).reg 7#5) 16)
      (mulSelected s) := by
  have mask := pointMask_effect (mulAdded s)
  have limit : (mulMasked s).reg 28#5 = (mulMasked s).reg 7#5 + 128#64 := by
    rw [show (mulMasked s).reg 7#5 = _ from mask.start]
    exact mask.limit
  have wrap : ((mulMasked s).reg 7#5).toNat + 128 < 2 ^ 64 := by
    rw [show (mulMasked s).reg 7#5 = _ from mask.start]
    exact place.noWrap
  have code (j : Nat) (bound : j < byteLength pointSelectImage + 2) :
      scope.protected ((mulMasked s).pc + BitVec.ofNat 64 j) := by
    have executable := (place.select.iterate ⟨0, by decide⟩).placement.executable
    exact rights.exec _ ((allPerm_true_iff _ _ _ _).mp executable j bound)
  exact selectLoop_borrowedPublic (scalarBit (mulAdded s)) mask.mask limit wrap place.select code rights

theorem mulSelected_PC {s : CPU} (place : PointMulIterationPlacement s) :
    (mulSelected s).pc = (mulMasked s).pc + 30#64 := by
  have mask := pointMask_effect (mulAdded s)
  have limit : (mulMasked s).reg 28#5 = (mulMasked s).reg 7#5 + 128#64 := by
    rw [show (mulMasked s).reg 7#5 = _ from mask.start]
    exact mask.limit
  have wrap : ((mulMasked s).reg 7#5).toNat + 128 < 2 ^ 64 := by
    rw [show (mulMasked s).reg 7#5 = _ from mask.start]
    exact place.noWrap
  have ran := selectLoop_effect (mulMasked s) (scalarBit (mulAdded s)) mask.mask limit wrap 16 (by decide)
  exact ran.pc

private theorem selectorLength (pc addr : BitVec 64) (n : Nat) :
    (selectorEvents pc addr n).length = n * 8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selectorEvents, List.length_append, ih]
    have next : (selectEvents pc (addr + BitVec.ofNat 64 (8 * n))).length = 8 := rfl
    rw [next]
    omega

set_option maxRecDepth 8192 in
theorem mulIteration_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (first : PointMulIterationPlacement s) (second : PointMulIterationPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : MulIterationPublicMatch s t) :
    ∃ es, BorrowedSailTrace a.protected s es (mulIteration s) ∧ BorrowedSailTrace b.protected t es (mulIteration t) ∧ es.length ≤ 262976 := by
  obtain ⟨_, callDoubleS, callDoubleT, doublePublic, callDoubleCount⟩ :=
    doubleCall_sailTracePublic_count first second rs rt same.entryPC same.stack
  obtain ⟨_, doubleS, doubleT, doubleCount⟩ := pointCore_sailTracePublic_count .doubling first.doubling second.doubling
    (rs.preserved callDoubleS.permissions) (rt.preserved callDoubleT.permissions) doublePublic
    first.doubleInput.aligned first.doubleInput.startPC second.doubleInput.startPC
  have throughDoubleS := callDoubleS.append doubleS
  have throughDoubleT := callDoubleT.append doubleT
  obtain ⟨_, callAddS, callAddT, addPublic, callAddCount⟩ := addCall_sailTracePublic_count first second
    (rs.preserved throughDoubleS.permissions) (rt.preserved throughDoubleT.permissions) same.doublePC same.doubleStack
  have intoAddS := throughDoubleS.append callAddS
  have intoAddT := throughDoubleT.append callAddT
  obtain ⟨_, addedS, addedT, addCount⟩ := pointCore_sailTracePublic_count .addition first.addition second.addition
    (rs.preserved intoAddS.permissions) (rt.preserved intoAddT.permissions) addPublic
    first.addInput.aligned first.addInput.startPC second.addInput.startPC
  have throughAddS := intoAddS.append addedS
  have throughAddT := intoAddT.append addedT
  have maskPublic : PublicFlow maskPublicRegisters (mulAdded s) (mulAdded t) := by
    refine ⟨same.addPC, ?_⟩
    intro r held
    simp only [maskPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl
    · exact same.scalar
    · exact same.index
  obtain ⟨_, maskS, maskT, maskCount⟩ := pointMask_sailTracePublic_count first.mask second.mask
    (rs.preserved throughAddS.permissions) (rt.preserved throughAddT.permissions) maskPublic
  have maskedS := throughAddS.append maskS
  have maskedT := throughAddT.append maskT
  have pcS := (pointMask_effect (mulAdded s)).pc
  have pcT := (pointMask_effect (mulAdded t)).pc
  have maskPC : (mulMasked s).pc = (mulMasked t).pc := pcS.trans ((congrArg (· + 32#64) same.addPC).trans pcT.symm)
  have maskSP : (mulMasked s).reg 7#5 = (mulMasked t).reg 7#5 :=
    (pointMask_effect (mulAdded s)).start.trans (same.addStack.trans (pointMask_effect (mulAdded t)).start.symm)
  have selectorSame : selectorEvents (mulMasked s).pc ((mulMasked s).reg 7#5) 16 =
      selectorEvents (mulMasked t).pc ((mulMasked t).reg 7#5) 16 := by
    rw [maskPC, maskSP]
  have selectedS := maskedS.append (mulRound_selectSail first (rs.preserved maskedS.permissions))
  have selectedT := maskedT.append (selectorSame.symm ▸ mulRound_selectSail second (rt.preserved maskedT.permissions))
  have selPC := (mulSelected_PC first).trans ((congrArg (· + 30#64) maskPC).trans (mulSelected_PC second).symm)
  have latchSame : [[Crypto.RISCV64.Access.fetch (mulSelected s).pc 2],
      [.fetch ((mulSelected s).pc + 2#64) 4]] =
      [[Crypto.RISCV64.Access.fetch (mulSelected t).pc 2], [.fetch ((mulSelected t).pc + 2#64) 4]] := by
    rw [selPC]
  have latchS := scalarLatch_borrowedPublic (mulSelected s) first.latch (rs.preserved selectedS.permissions)
  have latchT := scalarLatch_borrowedPublic (mulSelected t) second.latch (rt.preserved selectedT.permissions)
  refine ⟨_, selectedS.append latchS, selectedT.append (latchSame.symm ▸ latchT), ?_⟩
  have calls : pointDoubleCall.length + pointAddCall.length + 2 ≤ 32 := by decide +kernel
  simp only [List.length_append, callDoubleCount, callAddCount, selectorLength, List.length_cons, List.length_nil]
  omega

set_option maxRecDepth 8192 in
theorem mulIteration_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (first : PointMulIterationPlacement s) (second : PointMulIterationPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : MulIterationPublicMatch s t) :
    ∃ es, BorrowedSailTrace a.protected s es (mulIteration s) ∧ BorrowedSailTrace b.protected t es (mulIteration t) := by
  obtain ⟨es, a', b', _⟩ := mulIteration_sailTracePublic_count first second rs rt same
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.RISCV64

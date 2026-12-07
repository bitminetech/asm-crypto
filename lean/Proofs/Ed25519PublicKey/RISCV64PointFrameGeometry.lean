import Proofs.Ed25519PublicKey.RISCV64PointMulIndex
import Proofs.Ed25519PublicKey.RISCV64PointMulCallArgs
import Proofs.Ed25519PublicKey.RISCV64PointMulOutside
import Proofs.Ed25519PublicKey.RISCV64PointCoreFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (savedBase reservedStack)

private theorem slotExtent (op : PointOperation) :
    ∀ i : Fin op.callCount, let dst := (op.callAt i.val).destination
      (dst.base = 2#5 → dst.offset + 32 ≤ op.locals) ∧
      (dst.base = 8#5 → dst.offset + 32 ≤ 128) := by
  cases op <;> decide +kernel

private theorem localsBound (op : PointOperation) : op.locals ≤ 576 := by cases op <;> decide

private theorem offset_above (sp : Addr) (a b : Nat) (small : a + b < 2^64) :
    (sp + BitVec.ofNat 64 a - (sp - BitVec.ofNat 64 b)).toNat = a + b := by
  have delta : sp + BitVec.ofNat 64 a - (sp - BitVec.ofNat 64 b) =
      BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      _ = (sp + -sp) + (BitVec.ofNat 64 a + BitVec.ofNat 64 b) := by ac_rfl
      _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]
  rw [delta, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem offset_below (sp : Addr) (a b : Nat) (ordered : b ≤ a) (small : a < 2^64) :
    (sp + BitVec.ofNat 64 a - (sp + BitVec.ofNat 64 b)).toNat = a - b := by
  have delta : sp + BitVec.ofNat 64 a - (sp + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
    rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 b + BitVec.ofNat 64 (a - b) by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le ordered]]
    rw [← BitVec.add_assoc, BitVec.add_comm (sp + BitVec.ofNat 64 b), BitVec.add_sub_cancel]
  rw [delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem wrappedStackOffset (sp : Addr) (a b bytes : Nat) (ordered : a < b)
    (small : b ≤ 1024) (extent : bytes ≤ 1024) :
    bytes ≤ (sp + BitVec.ofNat 64 a - (sp + BitVec.ofNat 64 b)).toNat := by
  have delta : sp + BitVec.ofNat 64 b - (sp + BitVec.ofNat 64 a) = BitVec.ofNat 64 (b - a) := by
    rw [show BitVec.ofNat 64 b = BitVec.ofNat 64 a + BitVec.ofNat 64 (b - a) by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]]
    rw [← BitVec.add_assoc, BitVec.add_comm (sp + BitVec.ofNat 64 a), BitVec.add_sub_cancel]
  have reversed : sp + BitVec.ofNat 64 a - (sp + BitVec.ofNat 64 b) =
      -(sp + BitVec.ofNat 64 b - (sp + BitVec.ofNat 64 a)) := by
    rw [BitVec.neg_sub, BitVec.sub_eq_add_neg]
    exact BitVec.add_comm _ _
  rw [reversed, delta, BitVec.toNat_neg, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem internal (sp : Addr) (frame off : Nat) (fit : off ≤ frame) :
    sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 (frame - off) := by
  rw [show BitVec.ofNat 64 frame = BitVec.ofNat 64 (frame - off) + BitVec.ofNat 64 off by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fit], ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
private theorem pointCore_protectsOutside (op : PointOperation) (s : CPU) (inv : PointCoreInput op s)
    (outputOff byteOff : Nat) (dst : s.reg 10#5 = s.reg 2#5 + BitVec.ofNat 64 outputOff)
    (outside : byteOff < outputOff ∨ outputOff + 128 ≤ byteOff)
    (outputSmall : outputOff ≤ 896) (small : byteOff ≤ 1024) :
    let p := s.reg 2#5 + BitVec.ofNat 64 byteOff
    PointBodyProtected op s p ∧ 104 ≤ (p - savedBase s).toNat := by
  let sp := s.reg 2#5
  let room := op.locals + 112
  have roomSmall : room ≤ 688 := by have := localsBound op; omega
  have roomLarge : 256 ≤ room := by cases op <;> decide
  obtain ⟨destination, left, operands⟩ := pointOperand_stacks op s inv
  have destSP : (pointDestination op s).reg 2#5 = sp - BitVec.ofNat 64 room := destination
  have leftSP : (pointLeft op s).reg 2#5 = sp - BitVec.ofNat 64 room := left
  have operandSP : (pointOperands op s).reg 2#5 = sp - BitVec.ofNat 64 room := operands
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [snapshotBase, destSP, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      offset_above sp byteOff room (by omega)]
    omega
  · intro addition
    rw [snapshotBase, leftSP, internal sp room 128 (by cases op <;> decide),
      offset_above sp byteOff (room - 128) (by omega)]
    omega
  · intro i
    have extent := slotExtent op i
    cases loc : (op.callAt i.val).destination with
    | stack off =>
      have below : off + 32 ≤ op.locals := by simpa [loc, DataArg.base, DataArg.offset] using extent.1
      have fit : off ≤ room := by unfold room; omega
      rw [DataArg.address, DataArg.base, DataArg.offset, operandSP, internal sp room off fit,
        offset_above sp byteOff (room - off) (by omega)]
      omega
    | result off =>
      have below : off + 32 ≤ 128 := by simpa [loc, DataArg.base, DataArg.offset] using extent.2
      rw [DataArg.address, DataArg.base, DataArg.offset, inv.destination, dst, BitVec.add_assoc, ← BitVec.ofNat_add]
      rcases outside with before | after
      · exact wrappedStackOffset sp byteOff (outputOff + off) 32 (by omega) (by omega) (by decide)
      · rw [offset_below sp byteOff (outputOff + off) (by omega) (by omega)]
        omega
  · rw [operandSP, BitVec.sub_sub, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add,
      offset_above sp byteOff (room + 64) (by omega)]
    omega
  · change 104 ≤ (sp + BitVec.ofNat 64 byteOff - (sp - BitVec.ofNat 64 112)).toNat
    rw [offset_above sp byteOff 112 (by omega)]
    omega

set_option maxRecDepth 8192 in
theorem pointMulRound_protectsAbove (s : CPU) (inv : PointMulIterationGeometry s) (off : Nat)
    (above : 256 ≤ off) (size : off ≤ 1024) :
    PointMulRoundOutside s (s.reg 2#5 + BitVec.ofNat 64 off) := by
  have double := doubleEntry_args s
  have doubledSP := (pointCore_abi .doubling (doubleEntry s) inv.beforeDouble inv.doubleFrame).stack.trans double.stack
  have add := addEntry_args (mulDoubled s)
  have addSP := add.stack.trans doubledSP
  have addedSP :=
    (pointCore_abi .addition (addEntry (mulDoubled s)) inv.beforeAdd inv.addFrame).stack.trans addSP
  have doubleDst : (doubleEntry s).reg 10#5 = (doubleEntry s).reg 2#5 + BitVec.ofNat 64 0 := by
    rw [double.target, double.stack]
    simp
  have addDst : (addEntry (mulDoubled s)).reg 10#5 =
      (addEntry (mulDoubled s)).reg 2#5 + BitVec.ofNat 64 128 := by
    rw [add.target, add.stack]
  have beforeDouble := pointCore_protectsOutside .doubling (doubleEntry s) inv.beforeDouble 0 off
    doubleDst (.inr (by omega)) (by decide) size
  have beforeAdd := pointCore_protectsOutside .addition (addEntry (mulDoubled s)) inv.beforeAdd 128 off
    addDst (.inr (by omega)) (by decide) size
  rw [← double.stack]
  refine ⟨⟨beforeDouble.1, beforeDouble.2⟩, ?_, ?_⟩
  · rw [double.stack, ← addSP]
    exact ⟨beforeAdd.1, beforeAdd.2⟩
  · have base : (mulAdded s).reg 2#5 = s.reg 2#5 := addedSP
    have delta : (s.reg 2#5 + BitVec.ofNat 64 off - s.reg 2#5).toNat = off := by
      simpa using offset_above (s.reg 2#5) off 0 (by omega)
    rw [double.stack, base, delta]
    omega

set_option maxRecDepth 8192 in
def pointMulIterationGeometry (s : CPU)
    (beforeDouble : PointCoreInput .doubling (doubleEntry s))
    (doubleFrame : PointCoreSaved .doubling (doubleEntry s))
    (beforeAdd : PointCoreInput .addition (addEntry (mulDoubled s)))
    (addFrame : PointCoreSaved .addition (addEntry (mulDoubled s)))
    (noWrap : (s.reg 2#5).toNat + 128 < 2^64)
    (index : Fin 256)
    (indexReg : (mulSelected s).reg 18#5 = BitVec.ofNat 64 index.val) :
    PointMulIterationGeometry s := by
  have double := doubleEntry_args s
  have doubledSP := (pointCore_abi .doubling (doubleEntry s) beforeDouble doubleFrame).stack.trans double.stack
  have add := addEntry_args (mulDoubled s)
  have addSP := add.stack.trans doubledSP
  have addDst : (addEntry (mulDoubled s)).reg 10#5 =
      (addEntry (mulDoubled s)).reg 2#5 + BitVec.ofNat 64 128 := by
    rw [add.target, add.stack]
  refine ⟨beforeDouble, doubleFrame, beforeAdd, addFrame, ?_, noWrap, index, indexReg⟩
  intro j
  rw [← addSP]
  exact pointCore_protectsOutside .addition (addEntry (mulDoubled s)) beforeAdd 128 j.val
    addDst (.inl j.isLt) (by decide) (by have := j.isLt; omega)

set_option maxRecDepth 8192 in
theorem mulLoop_protectsAbove (s : CPU) (n off : Nat) (above : 256 ≤ off) (small : off ≤ 1024)
    (rounds : ∀ i < n, PointMulIterationGeometry (mulLoop s i)) :
    let address := s.reg 2#5 + BitVec.ofNat 64 off
    (mulLoop s n).mem.cells address = s.mem.cells address := by
  apply mulLoop_outside s n _ rounds
  intro i hi
  have stack := mulLoop_stack s i (fun j hj => rounds j (by omega))
  rw [← stack]
  exact pointMulRound_protectsAbove (mulLoop s i) (rounds i hi) off above small

structure PointMulIterationCalls (s : CPU) where
  beforeDouble : PointCoreInput .doubling (doubleEntry s)
  doubleFrame : PointCoreSaved .doubling (doubleEntry s)
  beforeAdd : PointCoreInput .addition (addEntry (mulDoubled s))
  addFrame : PointCoreSaved .addition (addEntry (mulDoubled s))

private theorem pointMulCounterValue (i : Fin 256) :
    255#64 - BitVec.ofNat 64 i.val = BitVec.ofNat 64 (255 - i.val) :=
  (show ∀ j : Fin 256, 255#64 - BitVec.ofNat 64 j.val = BitVec.ofNat 64 (255 - j.val) by decide +kernel) i

attribute [local irreducible] mulLoop mulSelected

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
noncomputable def pointMulLoopGeometry (s : CPU)
    (initialIndex : s.reg 18#5 = 255#64)
    (initialStack : (s.reg 2#5).toNat + 128 < 2^64)
    (calls : ∀ i < 256, PointMulIterationCalls (mulLoop s i)) :
    ∀ i < 256, PointMulIterationGeometry (mulLoop s i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    let r := mulLoop s i
    let localCalls := calls i hi
    have priorRounds : ∀ j < i, PointMulIterationGeometry (mulLoop s j) :=
      fun j hj => ih j hj (by omega)
    have noWrap : (r.reg 2#5).toNat + 128 < 2^64 := by
      rw [show r.reg 2#5 = s.reg 2#5 from mulLoop_stack s i priorRounds]
      exact initialStack
    have selected : (mulSelected r).reg 18#5 = BitVec.ofNat 64 (255 - i) := by
      calc
        _ = r.reg 18#5 := mulSelected_index_of_calls r localCalls.beforeDouble localCalls.doubleFrame
          localCalls.beforeAdd localCalls.addFrame
        _ = s.reg 18#5 - BitVec.ofNat 64 i := mulLoop_index s i priorRounds
        _ = _ := by rw [initialIndex]; exact pointMulCounterValue ⟨i, hi⟩
    exact pointMulIterationGeometry r localCalls.beforeDouble localCalls.doubleFrame localCalls.beforeAdd
      localCalls.addFrame noWrap ⟨255 - i, by omega⟩ selected

end Crypto.Ed25519.PublicKey.RISCV64

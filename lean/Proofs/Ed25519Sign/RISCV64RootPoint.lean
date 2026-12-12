import Proofs.Ed25519Sign.RISCV64PointResources
import Proofs.Ed25519Sign.RISCV64ChildStage

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey (basePointBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment MultiplierText EncoderText Run)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

structure Multiply.Input (base : Addr) (root : CPU) (scope : BorrowScope) where
  layout : Multiply.Layout base root scope
  text : MultiplierText (Multiply.mulBase base) root
  point : RAMWindow (Multiply.basePointRegion base).base 128
  readable : ∀ p, (Multiply.basePointRegion base).Contains p → root.mem.canRead p 1 = true
  bytes : ∀ i : Fin 128, root.mem.read8 ((Multiply.basePointRegion base).base + BitVec.ofNat 64 i.val) =
    basePointBytes[i.val].toBitVec

def Multiply.Input.admit {base root scope} {entry : Entry base root scope} {env tick events m s slot}
    (input : Multiply.Input base root scope) (pre : Progress entry env tick events m s)
    (abi : Multiply.ABI slot base root s) : PointMul.RISCV64.Call (Multiply.mulBase base) :=
  Multiply.admit input.layout abi (Multiply.advanceText input.text pre.ran pre.owned input.layout) input.point
    (fun p hit => pre.ran.keepsReadable (.inl (input.layout.point p hit)) (input.readable p hit))
    (fun i => (sharedByte pre.ran pre.owned input.layout.separate (input.layout.point _
      (caller_region_contains_offset _ input.point.noWrap i.val i.isLt))).trans (input.bytes i))
    (entry.layout.advance pre.ran pre.owned).stack

theorem Multiply.Input.pointAt {base root scope} {entry : Entry base root scope} {env tick events m s slot}
    (input : Multiply.Input base root scope) (pre : Progress entry env tick events m s)
    (abi : Multiply.ABI slot base root s) :
    PointAdd.RISCV64.pointAt s (PointMul.RISCV64.inputRegion s).base = basePointBytes := by
  rw [(Multiply.geometry abi).2.2.1]
  apply Vector.ext
  intro i hi
  have hit := caller_region_contains_offset (Multiply.basePointRegion base) input.point.noWrap i hi
  have value := (sharedByte pre.ran pre.owned input.layout.separate (input.layout.point _ hit)).trans
    (input.bytes ⟨i, hi⟩)
  simp only [PointAdd.RISCV64.pointAt, Vector.getElem_ofFn, value, UInt8.ofBitVec_toBitVec]

theorem pairedMultiply {base rootA rootB scopeA scopeB}
    {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    (inputA : Multiply.Input base rootA scopeA) (inputB : Multiply.Input base rootB scopeB)
    (slot : Multiply.Slot) (stack : rootA.reg 2#5 = rootB.reg 2#5)
    (cursorA : Cursor base rootA s (stageStart slot.stage))
    (cursorB : Cursor base rootB t (stageStart slot.stage)) :
    ∃ (nextA nextB : Machine) (outA outB : CPU) (tail : List (List Access))
      (callA callB : PointMul.RISCV64.Call (Multiply.mulBase base)),
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      Cursor base rootA outA (stageSite slot.stage + 4) ∧ Cursor base rootB outB (stageSite slot.stage + 4) ∧
      Multiply.ABI slot base rootA callA.cpu ∧ Multiply.ABI slot base rootB callB.cpu ∧
      PointMul.RISCV64.ReferenceResult callA outA ∧ PointMul.RISCV64.ReferenceResult callB outB ∧
      PointAdd.RISCV64.pointAt callA.cpu (PointMul.RISCV64.inputRegion callA.cpu).base = basePointBytes ∧
      PointAdd.RISCV64.pointAt callB.cpu (PointMul.RISCV64.inputRegion callB.cpu).base = basePointBytes ∧
      (∀ p, scopeA.protected p → callA.cpu.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → callB.cpu.mem.read8 p = t.mem.read8 p) ∧
      (∀ p, scopeA.protected p → ¬(PointMul.RISCV64.borrow (Multiply.mulBase base) callA.cpu).exclusive p →
        outA.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → ¬(PointMul.RISCV64.borrow (Multiply.mulBase base) callB.cpu).exclusive p →
        outB.mem.read8 p = t.mem.read8 p) ∧ StageFacts s t outA outB tail.length (16 + PointMul.RISCV64.instructionBound) := by
  obtain ⟨_, _, u, v, front, dispatchedA, dispatchedB, enteredA, enteredB, bytesA, bytesB, dispatched⟩ :=
    pairedDispatch left right slot.stage cursorA.pc cursorB.pc
  have abiA := Multiply.childABI cursorA enteredA
  have abiB := Multiply.childABI cursorB enteredB
  let callA := inputA.admit dispatchedA abiA
  let callB := inputB.admit dispatchedB abiB
  have localA := enteredA.locals (by cases slot <;> decide) cursorA
  have localB := enteredB.locals (by cases slot <;> decide) cursorB
  have same : PointMul.RISCV64.SamePublic callA callB := by
    constructor
    · change u.reg 2#5 = v.reg 2#5
      rw [abiA.stack, abiB.stack, stack]
    · change u.reg 10#5 = v.reg 10#5
      rw [abiA.scalar, abiB.scalar, stack]
    · exact abiA.point.trans abiB.point.symm
    · change u.reg 12#5 = v.reg 12#5
      rw [abiA.result, abiB.result, stack]
    · exact abiA.link.trans abiB.link.symm
  have insideA := Multiply.contained inputA.layout abiA
  have insideB := Multiply.contained inputB.layout abiB
  obtain ⟨outA, outB, nextA, nextB, tail, bound, runA, runB, agreeA, agreeB, sysA, sysB, valueA, valueB, ownA, ownB⟩ :=
    Multiply.paired callA callB same insideA insideB envA envB
      (tick + (events ++ front).length) (tick + (events ++ front).length)
      _ _ dispatchedA.board dispatchedB.board dispatchedA.state dispatchedB.state
  refine ⟨nextA, nextB, outA, outB, front ++ tail, callA, callB,
    by simpa only [List.append_assoc] using (dispatchedA.append runA agreeA sysA
      (fun e h access seen => insideA.access (ownA e h access seen))),
    by simpa only [List.append_assoc] using (dispatchedB.append runB agreeB sysB
      (fun e h access seen => insideB.access (ownB e h access seen))),
    localA.returned (valueA.pc.trans abiA.link) valueA.stack valueA.saved,
    localB.returned (valueB.pc.trans abiB.link) valueB.stack valueB.saved,
    abiA, abiB, valueA, valueB, inputA.pointAt dispatchedA abiA, inputB.pointAt dispatchedB abiB,
    bytesA, bytesB, ?_, ?_, ?facts⟩
  case facts =>
    simpa only [List.length_append] using dispatched.append (⟨bound, valueA.platform, valueB.platform⟩ : StageFacts u v outA outB tail.length _)
  all_goals
    intro p held outside
    first | exact (workByte_kept runA ownA held outside).trans (bytesA p held) | exact (workByte_kept runB ownB held outside).trans (bytesB p held)

structure Encode.Input (base : Addr) (root : CPU) (scope : BorrowScope) where
  layout : Encode.Layout base root scope
  text : EncoderText (Encode.encodeBase base) root

def Encode.Input.admit {base root scope} {entry : Entry base root scope} {env tick events m s slot}
    (input : Encode.Input base root scope) (pre : Progress entry env tick events m s)
    (abi : Encode.ABI slot base root s) (valid : PointEncode.WellFormed (PointEncode.RISCV64.pointAt s)) :
    PointEncode.RISCV64.Call (Encode.encodeBase base) :=
  Encode.admit input.layout abi (Encode.advanceText input.text pre.ran pre.owned input.layout) valid
    (entry.layout.advance pre.ran pre.owned).stack

theorem Encode.Input.pointKept {base root scope s out slot} (input : Encode.Input base root scope)
    (abi : Encode.ABI slot base root out)
    (kept : ∀ p, scope.protected p → out.mem.read8 p = s.mem.read8 p) :
    PointAdd.RISCV64.pointAt s (root.reg 2#5 - 592#64 + 352#64) = PointEncode.RISCV64.pointAt out := by
  have region := (Encode.geometry abi).2.1
  apply Vector.ext
  intro j fit
  simp only [PointAdd.RISCV64.pointAt, PointEncode.RISCV64.pointAt, Vector.getElem_ofFn]
  have valid : (PointEncode.RISCV64.inputRegion out).Valid := by
    rw [region]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ input.layout.stack.noWrap (by change 1840 ≤ 1952; decide)
  have inside := caller_region_contains_offset (PointEncode.RISCV64.inputRegion out) valid j fit
  have held : scope.protected ((PointEncode.RISCV64.inputRegion out).base + BitVec.ofNat 64 j) :=
    .inr (input.layout.inside (by decide : 1712 + 128 ≤ 1952) (region ▸ inside))
  have addr : (PointEncode.RISCV64.inputRegion out).base = root.reg 2#5 - 592#64 + 352#64 := abi.point
  have memory := kept _ held
  conv at memory => rhs; rw [addr]
  exact (congrArg UInt8.ofBitVec memory).symm

theorem pairedEncode {base rootA rootB scopeA scopeB}
    {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    (inputA : Encode.Input base rootA scopeA) (inputB : Encode.Input base rootB scopeB)
    (validA : PointEncode.WellFormed (PointAdd.RISCV64.pointAt s
      (rootA.reg 2#5 - 592#64 + 352#64)))
    (validB : PointEncode.WellFormed (PointAdd.RISCV64.pointAt t
      (rootB.reg 2#5 - 592#64 + 352#64)))
    (slot : Encode.Slot) (stack : rootA.reg 2#5 = rootB.reg 2#5)
    (cursorA : Cursor base rootA s (stageStart slot.stage))
    (cursorB : Cursor base rootB t (stageStart slot.stage)) :
    ∃ (nextA nextB : Machine) (outA outB : CPU) (tail : List (List Access))
      (callA callB : PointEncode.RISCV64.Call (Encode.encodeBase base)),
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      Cursor base rootA outA (stageSite slot.stage + 4) ∧ Cursor base rootB outB (stageSite slot.stage + 4) ∧
      Encode.ABI slot base rootA callA.cpu ∧ Encode.ABI slot base rootB callB.cpu ∧
      PointEncode.RISCV64.ReferenceResult callA outA ∧ PointEncode.RISCV64.ReferenceResult callB outB ∧
      PointEncode.RISCV64.pointAt callA.cpu = PointAdd.RISCV64.pointAt s (rootA.reg 2#5 - 592#64 + 352#64) ∧
      PointEncode.RISCV64.pointAt callB.cpu = PointAdd.RISCV64.pointAt t (rootB.reg 2#5 - 592#64 + 352#64) ∧
      (∀ p, scopeA.protected p → ¬(PointEncode.RISCV64.borrow (Encode.encodeBase base) callA.cpu).exclusive p →
        outA.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → ¬(PointEncode.RISCV64.borrow (Encode.encodeBase base) callB.cpu).exclusive p →
        outB.mem.read8 p = t.mem.read8 p) ∧ StageFacts s t outA outB tail.length (16 + PointEncode.RISCV64.instructionBound) := by
  obtain ⟨_, _, u, v, front, dispatchedA, dispatchedB, enteredA, enteredB, bytesA, bytesB, dispatched⟩ :=
    pairedDispatch left right slot.stage cursorA.pc cursorB.pc
  have abiA := Encode.childABI cursorA enteredA
  have abiB := Encode.childABI cursorB enteredB
  let callA := inputA.admit dispatchedA abiA (inputA.pointKept abiA bytesA ▸ validA)
  let callB := inputB.admit dispatchedB abiB (inputB.pointKept abiB bytesB ▸ validB)
  have localA := enteredA.locals (by cases slot <;> decide) cursorA
  have localB := enteredB.locals (by cases slot <;> decide) cursorB
  have same : PointEncode.RISCV64.SamePublic callA.toInvocation callB.toInvocation := by
    constructor
    · change u.reg 2#5 = v.reg 2#5
      rw [abiA.stack, abiB.stack, stack]
    · change u.reg 10#5 = v.reg 10#5
      rw [abiA.point, abiB.point, stack]
    · change u.reg 11#5 = v.reg 11#5
      rw [abiA.output, abiB.output, stack]
    · exact abiA.link.trans abiB.link.symm
  have insideA := Encode.contained inputA.layout abiA
  have insideB := Encode.contained inputB.layout abiB
  obtain ⟨outA, outB, nextA, nextB, tail, bound, runA, runB, agreeA, agreeB, sysA, sysB, valueA, valueB, ownA, ownB⟩ :=
    Encode.paired callA callB same insideA insideB envA envB
      (tick + (events ++ front).length) (tick + (events ++ front).length)
      _ _ dispatchedA.board dispatchedB.board dispatchedA.state dispatchedB.state
  refine ⟨nextA, nextB, outA, outB, front ++ tail, callA, callB,
    by simpa only [List.append_assoc] using (dispatchedA.append runA agreeA sysA
      (fun e h access seen => insideA.access (ownA e h access seen))),
    by simpa only [List.append_assoc] using (dispatchedB.append runB agreeB sysB
      (fun e h access seen => insideB.access (ownB e h access seen))),
    localA.returned (valueA.pc.trans abiA.link) valueA.stack valueA.saved,
    localB.returned (valueB.pc.trans abiB.link) valueB.stack valueB.saved,
    abiA, abiB, valueA, valueB,
    (inputA.pointKept abiA bytesA).symm, (inputB.pointKept abiB bytesB).symm, ?_, ?_, ?facts⟩
  case facts =>
    simpa only [List.length_append] using dispatched.append (⟨bound, valueA.platform, valueB.platform⟩ : StageFacts u v outA outB tail.length _)
  all_goals
    intro p held outside
    first | exact (workByte_kept runA ownA held outside).trans (bytesA p held) | exact (workByte_kept runB ownB held outside).trans (bytesB p held)

#print axioms pairedMultiply
#print axioms pairedEncode

end Crypto.Ed25519.Sign.RISCV64

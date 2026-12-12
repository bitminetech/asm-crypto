import Proofs.Ed25519Sign.RISCV64Dispatch
import Proofs.Ed25519PointMul.RISCV64Equal

namespace Crypto.Ed25519.Sign.RISCV64.Multiply

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort (RAMWindow Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Ed25519.PublicKey (basePointBytes basePointBytes_formed)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (MultiplierText Contained Environment Run)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlices_disjoint)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)

inductive Slot where
  | publicKey | nonce

def Slot.stage : Slot → Stage
  | .publicKey => .publicMultiply
  | .nonce => .nonceMultiply

def Slot.scalarOffset : Slot → Nat
  | .publicKey => 0
  | .nonce => 256

abbrev mulBase (base : Addr) := base + 2656#64
abbrev basePointRegion (base : Addr) : Region := ⟨base + 6352#64, 128⟩

structure ABI (slot : Slot) (base : Addr) (s entered : CPU) : Prop where
  pc : entered.pc = mulBase base
  stack : entered.reg 2#5 = s.reg 2#5 - 592#64
  scalar : entered.reg 10#5 = s.reg 2#5 - 592#64 + BitVec.ofNat 64 slot.scalarOffset
  point : entered.reg 11#5 = base + 6352#64
  result : entered.reg 12#5 = s.reg 2#5 - 592#64 + 352#64
  link : entered.reg 1#5 = base + BitVec.ofNat 64 (stageSite slot.stage + 4)

structure Layout (base : Addr) (root : CPU) (scope : BorrowScope) : Prop where
  stack : RAMWindow (rootFrame root).base 1952
  stackFits : 1952 ≤ (root.reg 2#5).toNat
  stackAligned : (root.reg 2#5).toNat % 16 = 0
  baseAligned : base.toNat % 8 = 0
  inside : ∀ {off n p}, off + n ≤ 1952 → (regionSlice (rootFrame root) off n).Contains p → scope.exclusive p
  linked : ∀ p, PointMul.RISCV64.linkedText (mulBase base) p → scope.shared p
  coefficient : ∀ p, (PointMul.RISCV64.coefficientRegion (mulBase base)).Contains p → scope.shared p
  point : ∀ p, (basePointRegion base).Contains p → scope.shared p
  separate : ∀ p, scope.shared p → scope.exclusive p → False

theorem childABI {slot base root before out}
    (cursor : Cursor base root before (stageStart slot.stage))
    (entry : ChildEntry slot.stage base before out) : ABI slot base root out := by
  have a0 := congrArg Prod.fst entry.args
  have a1 := congrArg (fun p => p.2.1) entry.args
  have a2 := congrArg (fun p => p.2.2.1) entry.args
  refine ⟨?_, entry.stack.trans cursor.stack, ?_, ?_, ?_, entry.link⟩
  · cases slot <;> exact entry.pc
  · cases slot <;> simpa only [arguments, Slot.stage, stageArguments, Slot.scalarOffset,
        cursor.stack, show before.reg 2 = before.reg 2#5 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using a0
  · cases slot <;> simpa only [arguments, Slot.stage, stageArguments, cursor.pc, BitVec.add_assoc] using a1
  · cases slot <;> simpa only [arguments, Slot.stage, stageArguments, cursor.stack, show before.reg 2 = before.reg 2#5 from rfl] using a2

private theorem ByteArea.readRegion {s : CPU} {p start : Addr} {n : Nat}
    (area : ByteArea s start n) (hit : (⟨start, n⟩ : Region).Contains p) : s.mem.canRead p 1 = true := by
  have small : (p - start).toNat < n := by
    have lower : start.toNat ≤ p.toNat := hit.1
    rw [BitVec.toNat_sub_of_le lower]
    have bound := hit.2
    change p.toNat < start.toNat + n at bound
    omega
  exact (congrArg (fun q => s.mem.canRead q 1) (address_reconstruct start p)).symm.trans (area.read _ small)

private theorem ByteArea.writeRegion {s : CPU} {p start : Addr} {n : Nat}
    (area : ByteArea s start n) (hit : (⟨start, n⟩ : Region).Contains p) : s.mem.canWrite p 1 = true := by
  have small : (p - start).toNat < n := by
    have lower : start.toNat ≤ p.toNat := hit.1
    rw [BitVec.toNat_sub_of_le lower]
    have bound := hit.2
    change p.toNat < start.toNat + n at bound
    omega
  exact (congrArg (fun q => s.mem.canWrite q 1) (address_reconstruct start p)).symm.trans (area.write _ small)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem geometry {base root entered slot} (args : ABI slot base root entered) :
    PointMul.RISCV64.stackRegion entered = regionSlice (rootFrame root) 112 1248 ∧
      PointMul.RISCV64.scalarRegion entered = regionSlice (rootFrame root) (1360 + slot.scalarOffset) 32 ∧
      PointMul.RISCV64.inputRegion entered = basePointRegion base ∧
      PointMul.RISCV64.outputRegion entered = regionSlice (rootFrame root) 1712 128 := by
  have stackSlot : PointMul.RISCV64.stackRegion entered = regionSlice (rootFrame root) 112 1248 := by
    unfold PointMul.RISCV64.stackRegion
    rw [args.stack, frameSlice root _ _ (by decide), BitVec.sub_sub]
    rfl
  have scalarSlot : PointMul.RISCV64.scalarRegion entered = regionSlice (rootFrame root) (1360 + slot.scalarOffset) 32 := by
    unfold PointMul.RISCV64.scalarRegion
    rw [args.scalar]
    cases slot <;> rw [frameSlice root _ _ (by decide)] <;> congr 1 <;> simp only [Slot.scalarOffset] <;> bv_omega
  have pointSlot : PointMul.RISCV64.inputRegion entered = basePointRegion base := by
    unfold PointMul.RISCV64.inputRegion basePointRegion
    rw [args.point]
  have outSlot : PointMul.RISCV64.outputRegion entered = regionSlice (rootFrame root) 1712 128 := by
    unfold PointMul.RISCV64.outputRegion
    rw [args.result, frameSlice root _ _ (by decide)]
    congr 1
    bv_omega
  exact ⟨stackSlot, scalarSlot, pointSlot, outSlot⟩

theorem contained {base root entered scope slot} (layout : Layout base root scope)
    (args : ABI slot base root entered) : Contained (PointMul.RISCV64.borrow (mulBase base) entered) scope := by
  obtain ⟨stackSlot, scalarSlot, pointSlot, outSlot⟩ := geometry args
  refine ⟨?_, ?_⟩
  · intro p found
    rcases found with (h | h | h | h) | h | h
    · exact .inl (layout.linked p h)
    · exact .inl (layout.coefficient p h)
    · exact .inr (layout.inside (by cases slot <;> decide : 1360 + slot.scalarOffset + 32 ≤ 1952) (scalarSlot ▸ h))
    · exact .inl (layout.point p (pointSlot ▸ h))
    · exact .inr (layout.inside (by decide : 112 + 1248 ≤ 1952) (stackSlot ▸ h))
    · exact .inr (layout.inside (by decide : 1712 + 128 ≤ 1952) (outSlot ▸ h))
  · intro p found
    rcases found with h | h
    · exact layout.inside (by decide : 112 + 1248 ≤ 1952) (stackSlot ▸ h)
    · exact layout.inside (by decide : 1712 + 128 ≤ 1952) (outSlot ▸ h)

def admit {base root entered scope} {slot : Slot} (layout : Layout base root scope) (args : ABI slot base root entered)
    (image : MultiplierText (mulBase base) entered)
    (input : RAMWindow (basePointRegion base).base 128)
    (inputRead : ∀ p, (basePointRegion base).Contains p → entered.mem.canRead p 1 = true)
    (inputBytes : ∀ i : Fin 128, entered.mem.read8 ((basePointRegion base).base + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec)
    (frame : ByteArea entered (rootFrame root).base 1952) : PointMul.RISCV64.Call (mulBase base) := by
  have stackSlot := (geometry args).1
  have scalarSlot := (geometry args).2.1
  have pointSlot := (geometry args).2.2.1
  have outSlot := (geometry args).2.2.2
  have sp : (entered.reg 2#5).toNat = (root.reg 2#5).toNat - 592 := by
    rw [args.stack, BitVec.toNat_sub_of_le (Nat.le_trans (by decide : (592#64 : Addr).toNat ≤ 1952) layout.stackFits)]
    rfl
  have stack : ByteArea entered (PointMul.RISCV64.stackRegion entered).base 1248 := by
    rw [stackSlot]
    exact frame.slice 112 1248 (by decide) (by decide) (by decide)
  have scalar : ByteArea entered (PointMul.RISCV64.scalarRegion entered).base 32 := by
    rw [scalarSlot]
    exact frame.slice (1360 + slot.scalarOffset) 32 (by cases slot <;> decide) (by cases slot <;> decide) (by decide)
  have out : ByteArea entered (PointMul.RISCV64.outputRegion entered).base 128 := by
    rw [outSlot]
    exact frame.slice 1712 128 (by decide) (by decide) (by decide)
  have reads (p : Addr) (read : PointMul.RISCV64.shared (mulBase base) entered p) :
      scope.shared p ∨ (regionSlice (rootFrame root) (1360 + slot.scalarOffset) 32).Contains p := by
    rcases read with text | coefficient | scalarHit | point
    · exact .inl (layout.linked p text)
    · exact .inl (layout.coefficient p coefficient)
    · exact .inr (scalarSlot ▸ scalarHit)
    · exact .inl (layout.point p (pointSlot ▸ point))
  have exactPoint : PointAdd.RISCV64.pointAt entered (PointMul.RISCV64.inputRegion entered).base = basePointBytes := by
    rw [pointSlot]
    apply Vector.ext
    intro i hi
    simp only [PointAdd.RISCV64.pointAt, Vector.getElem_ofFn, inputBytes ⟨i, hi⟩]
  refine ⟨entered, args.pc, aligned_add _ _ layout.baseAligned (by decide), image.text, image.add, image.double,
    image.addField, image.doubleField, stack, by rw [sp]; have := layout.stackFits; omega,
    by rw [sp]; have := layout.stackAligned; have := layout.stackFits; omega,
    scalar.ram, fun _ hit => ByteArea.readRegion scalar hit, pointSlot ▸ input, ?_, fun p hit => inputRead p (pointSlot ▸ hit),
    image.coefficient, image.coefficientRead, image.coefficientLoaded, out.ram, out.aligned,
    fun _ hit => ByteArea.writeRegion out hit, ?_, ?_, ?_, ?_, exactPoint.symm ▸ basePointBytes_formed⟩
  · rw [pointSlot]
    exact aligned_add _ _ layout.baseAligned (by decide : (6352#64 : Addr).toNat % 8 = 0)
  · rw [args.link]
    exact evenAddress base layout.baseAligned _ (by cases slot <;> decide)
  · intro p inStack read
    rw [stackSlot] at inStack
    rcases reads p read with shared | localScalar
    · exact layout.separate p shared (layout.inside (by decide : 112 + 1248 ≤ 1952) inStack)
    · exact regionSlices_disjoint _ 112 1248 (1360 + slot.scalarOffset) 32 layout.stack.noWrap (by cases slot <;> decide)
        (by change 1360 + slot.scalarOffset + 32 ≤ 1952; cases slot <;> decide) p ⟨inStack, localScalar⟩
  · intro p inOutput read
    rw [outSlot] at inOutput
    rcases reads p read with shared | localScalar
    · exact layout.separate p shared (layout.inside (by decide : 1712 + 128 ≤ 1952) inOutput)
    · exact regionSlices_disjoint _ (1360 + slot.scalarOffset) 32 1712 128 layout.stack.noWrap (by cases slot <;> decide)
        (by change _ ≤ 1952; decide) p ⟨localScalar, inOutput⟩
  · rw [stackSlot, outSlot]
    exact regionSlices_disjoint _ 112 1248 1712 128 layout.stack.noWrap (by decide)
      (by change _ ≤ 1952; decide)


theorem paired {base parentA parentB} (a b : PointMul.RISCV64.Call (mulBase base))
    (same : PointMul.RISCV64.SamePublic a b)
    (insideA : Contained (PointMul.RISCV64.borrow (mulBase base) a.cpu) parentA)
    (insideB : Contained (PointMul.RISCV64.borrow (mulBase base) b.cpu) parentB)
    (envA : Environment parentA) (envB : Environment parentB) (tickA tickB : Nat)
    (m n : Machine) (boardA : ScalarBoard m) (boardB : ScalarBoard n)
    (stateA : StateAgrees m a.cpu) (stateB : StateAgrees n b.cpu) :
    ∃ u v nextA nextB events, events.length ≤ PointMul.RISCV64.instructionBound ∧
      Run envA tickA m a.cpu events nextA u ∧ Run envB tickB n b.cpu events nextB v ∧
      StateAgrees nextA u ∧ StateAgrees nextB v ∧
      SystemRegistersAgree m nextA ∧ SystemRegistersAgree n nextB ∧
      PointMul.RISCV64.ReferenceResult a u ∧ PointMul.RISCV64.ReferenceResult b v ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (PointMul.RISCV64.borrow (mulBase base) a.cpu) (memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (PointMul.RISCV64.borrow (mulBase base) b.cpu) (memoryEvent access)) := by
  let l := insideA.environment envA tickA
  let r := insideB.environment envB tickB
  let ea : a.Environment := ⟨l.schedule, l.event, l.permitted, m, boardA, stateA⟩
  let eb : b.Environment := ⟨r.schedule, r.event, r.permitted, n, boardB, stateB⟩
  obtain ⟨_, _, events, pathA, pathB, count, valueA, valueB⟩ := PointMul.RISCV64.serialPairedResult same
  obtain ⟨u, ⟨nextA, ranA, agreesA, sysA⟩, resultA, grantsA⟩ :=
    PointMul.RISCV64.scheduledResult a ea pathA valueA
  obtain ⟨v, ⟨nextB, ranB, agreesB, sysB⟩, resultB, grantsB⟩ :=
    PointMul.RISCV64.scheduledResult b eb pathB valueB
  exact ⟨u, v, nextA, nextB, events, count,
    by simpa only [Nat.add_zero] using insideA.embed envA tickA ranA,
    by simpa only [Nat.add_zero] using insideB.embed envB tickB ranB,
    agreesA, agreesB, sysA, sysB, resultA, resultB, grantsA, grantsB⟩

#print axioms admit
#print axioms paired

end Crypto.Ed25519.Sign.RISCV64.Multiply

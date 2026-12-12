import Proofs.Ed25519Sign.RISCV64Resources
import Proofs.Ed25519PointEncode.RISCV64Paired

namespace Crypto.Ed25519.Sign.RISCV64.Encode

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort (RAMWindow Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_slice)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (EncoderText)

open Crypto.RISCV64.SailPort (RAMWindow Machine ScalarBoard StateAgrees SystemRegistersAgree)

open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment Run)

inductive Slot where
  | publicKey | nonce

def Slot.stage : Slot → Stage
  | .publicKey => .publicEncode
  | .nonce => .nonceEncode

def Slot.output : Slot → Nat
  | .publicKey => 96
  | .nonce => 64

abbrev encodeBase (base : Addr) := base + 3856#64

structure ABI (slot : Slot) (base : Addr) (root entered : CPU) : Prop where
  pc : entered.pc = encodeBase base
  stack : entered.reg 2#5 = root.reg 2#5 - 592#64
  point : entered.reg 10#5 = root.reg 2#5 - 592#64 + 352#64
  output : entered.reg 11#5 = root.reg 2#5 - 592#64 + BitVec.ofNat 64 slot.output
  link : entered.reg 1#5 = base + BitVec.ofNat 64 (stageSite slot.stage + 4)

structure Layout (base : Addr) (root : CPU) (scope : BorrowScope) : Prop where
  stack : RAMWindow (rootFrame root).base 1952
  stackFits : 1952 ≤ (root.reg 2#5).toNat
  stackAligned : (root.reg 2#5).toNat % 16 = 0
  baseAligned : base.toNat % 8 = 0
  inside : ∀ {off n p}, off + n ≤ 1952 → (regionSlice (rootFrame root) off n).Contains p → scope.exclusive p
  code : ∀ p,
    ((⟨encodeBase base, 158⟩ : Region).Contains p ∨
      (FePow.RISCV64.entryRegion (PointEncode.RISCV64.powerBase (encodeBase base))).Contains p ∨
      (FePow.RISCV64.multiplierRegion (PointEncode.RISCV64.powerBase (encodeBase base))).Contains p ∨
      (PointEncode.RISCV64.freezeRegion (encodeBase base)).Contains p ∨
      (PointEncode.RISCV64.exponentRegion (encodeBase base)).Contains p) → scope.shared p
  separate : ∀ p, scope.shared p → scope.exclusive p → False

theorem childABI {slot base root before out}
    (cursor : Cursor base root before (stageStart slot.stage))
    (entry : ChildEntry slot.stage base before out) : ABI slot base root out := by
  have a0 := congrArg Prod.fst entry.args
  have a1 := congrArg (fun p => p.2.1) entry.args
  refine ⟨?_, entry.stack.trans cursor.stack, ?_, ?_, entry.link⟩
  · cases slot <;> exact entry.pc
  · cases slot <;> simpa only [arguments, Slot.stage, stageArguments, cursor.stack, show before.reg 2 = before.reg 2#5 from rfl] using a0
  · cases slot <;> simpa only [arguments, Slot.stage, stageArguments, Slot.output, cursor.stack, show before.reg 2 = before.reg 2#5 from rfl] using a1

private theorem reads {base root entered scope} {slot : Slot} (layout : Layout base root scope)
    (args : ABI slot base root entered)
    {p : Addr} (hit : PointEncode.RISCV64.readFootprint (encodeBase base) entered p) :
    scope.shared p ∨ (regionSlice (rootFrame root) 1712 128).Contains p := by
  rcases hit with code | power | multiply | freeze | exponent | input
  · exact .inl (layout.code p (.inl code))
  · exact .inl (layout.code p (.inr (.inl power)))
  · exact .inl (layout.code p (.inr (.inr (.inl multiply))))
  · exact .inl (layout.code p (.inr (.inr (.inr (.inl freeze)))))
  · exact .inl (layout.code p (.inr (.inr (.inr (.inr exponent)))))
  · right
    change (⟨entered.reg 10#5, 128⟩ : Region).Contains p at input
    rw [args.point] at input
    rw [frameSlice root _ _ (by decide)]
    have addr : root.reg 2#5 - 592#64 + 352#64 = root.reg 2#5 - BitVec.ofNat 64 (1952 - 1712) := by
      change root.reg 2#5 - 592#64 + 352#64 = root.reg 2#5 - 240#64
      bv_omega
    rwa [addr] at input

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem geometry {base root entered slot} (args : ABI slot base root entered) :
    PointEncode.RISCV64.stackRegion entered = regionSlice (rootFrame root) 880 480 ∧
      PointEncode.RISCV64.inputRegion entered = regionSlice (rootFrame root) 1712 128 ∧
      PointEncode.RISCV64.outputRegion entered = regionSlice (rootFrame root) (1360 + slot.output) 32 := by
  have frameSlot : PointEncode.RISCV64.stackRegion entered = regionSlice (rootFrame root) 880 480 := by
    unfold PointEncode.RISCV64.stackRegion
    rw [args.stack, frameSlice root _ _ (by decide), BitVec.sub_sub]
    rfl
  have pointSlot : PointEncode.RISCV64.inputRegion entered = regionSlice (rootFrame root) 1712 128 := by
    unfold PointEncode.RISCV64.inputRegion
    rw [args.point, frameSlice root _ _ (by decide)]
    congr 1
    bv_omega
  have destination : PointEncode.RISCV64.outputRegion entered =
      regionSlice (rootFrame root) (1360 + slot.output) 32 := by
    unfold PointEncode.RISCV64.outputRegion
    rw [args.output]
    cases slot <;> rw [frameSlice root _ _ (by decide)] <;> congr 1 <;> simp only [Slot.output] <;> bv_omega
  exact ⟨frameSlot, pointSlot, destination⟩

theorem contained {base root entered scope slot} (layout : Layout base root scope)
    (args : ABI slot base root entered) : Contained (PointEncode.RISCV64.borrow (encodeBase base) entered) scope := by
  obtain ⟨frameSlot, pointSlot, destination⟩ := geometry args
  have outFit : 1360 + slot.output + 32 ≤ 1952 := by cases slot <;> decide
  have stack (p : Addr) (h : (PointEncode.RISCV64.stackRegion entered).Contains p) : scope.exclusive p :=
    layout.inside (by decide : 880 + 480 ≤ 1952) (frameSlot ▸ h)
  have output (p : Addr) (h : (PointEncode.RISCV64.outputRegion entered).Contains p) : scope.exclusive p :=
    layout.inside outFit (destination ▸ h)
  refine ⟨?_, ?_⟩
  · intro p found
    rcases found with (h | h | h | h | h | h) | h | h
    · exact .inl (layout.code p (.inl h))
    · exact .inl (layout.code p (.inr (.inl h)))
    · exact .inl (layout.code p (.inr (.inr (.inl h))))
    · exact .inl (layout.code p (.inr (.inr (.inr (.inl h)))))
    · exact .inl (layout.code p (.inr (.inr (.inr (.inr h)))))
    · exact .inr (layout.inside (by decide : 1712 + 128 ≤ 1952) (pointSlot ▸ h))
    · exact .inr (stack p h)
    · exact .inr (output p h)
  · intro p found
    exact found.elim (stack p) (output p)

def admit {base root entered scope} {slot : Slot} (layout : Layout base root scope)
    (args : ABI slot base root entered)
    (image : EncoderText (encodeBase base) entered)
    (inputValid : PointEncode.WellFormed (PointEncode.RISCV64.pointAt entered))
    (frame : ByteArea entered (rootFrame root).base 1952) :
    PointEncode.RISCV64.Call (encodeBase base) := by
  have frameSlot := (geometry args).1
  have pointSlot := (geometry args).2.1
  have destination := (geometry args).2.2
  have outArea : ByteArea entered (PointEncode.RISCV64.outputRegion entered).base 32 := by
    rw [destination]
    exact frame.slice (1360 + slot.output) 32 (by cases slot <;> decide) (by cases slot <;> decide) (by decide)
  have outFit : 1360 + slot.output + 32 ≤ 1952 := by cases slot <;> decide
  have available : (entered.reg 2#5).toNat = (root.reg 2#5).toNat - 592 := by
    rw [args.stack, BitVec.toNat_sub_of_le (Nat.le_trans (by decide : (592#64 : Addr).toNat ≤ 1952) layout.stackFits)]
    rfl
  have stackAccess : ByteArea entered (PointEncode.RISCV64.stackRegion entered).base 480 := by
    rw [frameSlot]
    exact frame.slice 880 480 (by decide) (by decide) (by decide)
  have pointAccess : ByteArea entered (PointEncode.RISCV64.inputRegion entered).base 128 := by
    rw [pointSlot]
    exact frame.slice 1712 128 (by decide) (by decide) (by decide)
  have alignment : (encodeBase base).toNat % 8 = 0 := by
    unfold encodeBase
    exact aligned_add _ _ layout.baseAligned (by decide)
  refine ⟨entered, args.pc, by omega, image.text, image.power, image.multiply, image.freeze, stackAccess,
    by rw [available]; have := layout.stackFits; omega,
    by rw [available]; have := layout.stackAligned; have := layout.stackFits; omega,
    pointAccess.ram, pointAccess.aligned, ?_, outArea.ram, outArea.aligned,
    ?_, image.exponent, image.exponentAligned, image.exponentRead,
    ?_, ?_, ?_, ?_, inputValid, image.literal, alignment⟩
  · intro p hit
    have diff : (p - (PointEncode.RISCV64.inputRegion entered).base).toNat < 128 := by
      have lower : (PointEncode.RISCV64.inputRegion entered).base.toNat ≤ p.toNat := hit.1
      rw [BitVec.toNat_sub_of_le lower]
      have h := hit.2
      change p.toNat < (PointEncode.RISCV64.inputRegion entered).base.toNat + 128 at h
      omega
    exact (congrArg (fun q => entered.mem.canRead q 1)
      (address_reconstruct (PointEncode.RISCV64.inputRegion entered).base p)).symm.trans
      (pointAccess.read _ diff)
  · intro p hit
    have diff : (p - (PointEncode.RISCV64.outputRegion entered).base).toNat < 32 := by
      have lower : (PointEncode.RISCV64.outputRegion entered).base.toNat ≤ p.toNat := hit.1
      rw [BitVec.toNat_sub_of_le lower]
      have h := hit.2
      change p.toNat < (PointEncode.RISCV64.outputRegion entered).base.toNat + 32 at h
      omega
    exact (congrArg (fun q => entered.mem.canWrite q 1)
      (address_reconstruct (PointEncode.RISCV64.outputRegion entered).base p)).symm.trans
      (outArea.write _ diff)
  · rw [args.link]
    exact evenAddress base layout.baseAligned _ (by cases slot <;> decide)
  · intro p inFrame read
    rw [frameSlot] at inFrame
    rcases reads layout args read with code | point
    · exact layout.separate p code (layout.inside (by decide : 880 + 480 ≤ 1952) inFrame)
    · exact regionSlices_disjoint _ 880 480 1712 128 layout.stack.noWrap (by decide) (by change 1840 ≤ 1952; decide) p ⟨inFrame, point⟩
  · intro p out read
    rw [destination] at out
    rcases reads layout args read with code | point
    · exact layout.separate p code (layout.inside outFit out)
    · exact regionSlices_disjoint _ _ 32 1712 128 layout.stack.noWrap (by cases slot <;> decide)
        (by change 1840 ≤ 1952; decide) p ⟨out, point⟩
  · rw [frameSlot, destination]
    exact regionSlices_disjoint _ 880 480 _ 32 layout.stack.noWrap (by cases slot <;> decide) outFit

theorem paired {base parentA parentB} (a b : PointEncode.RISCV64.Call (encodeBase base))
    (same : PointEncode.RISCV64.SamePublic a.toInvocation b.toInvocation)
    (insideA : Contained (PointEncode.RISCV64.borrow (encodeBase base) a.cpu) parentA)
    (insideB : Contained (PointEncode.RISCV64.borrow (encodeBase base) b.cpu) parentB)
    (envA : Environment parentA) (envB : Environment parentB) (tickA tickB : Nat)
    (m n : Machine) (boardA : ScalarBoard m) (boardB : ScalarBoard n)
    (stateA : StateAgrees m a.cpu) (stateB : StateAgrees n b.cpu) :
    ∃ u v nextA nextB events, events.length ≤ PointEncode.RISCV64.instructionBound ∧
      Run envA tickA m a.cpu events nextA u ∧ Run envB tickB n b.cpu events nextB v ∧
      StateAgrees nextA u ∧ StateAgrees nextB v ∧
      SystemRegistersAgree m nextA ∧ SystemRegistersAgree n nextB ∧
      PointEncode.RISCV64.ReferenceResult a u ∧ PointEncode.RISCV64.ReferenceResult b v ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (PointEncode.RISCV64.borrow (encodeBase base) a.cpu) (memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (PointEncode.RISCV64.borrow (encodeBase base) b.cpu) (memoryEvent access)) := by
  let l := insideA.environment envA tickA
  let r := insideB.environment envB tickB
  let ea : a.Environment := ⟨l.schedule, l.event, l.permitted, m, boardA, stateA⟩
  let eb : b.Environment := ⟨r.schedule, r.event, r.permitted, n, boardB, stateB⟩
  obtain ⟨_, _, events, pathA, pathB, count, valueA, valueB⟩ := PointEncode.RISCV64.serialPairedResult same
  obtain ⟨u, ⟨nextA, ranA, agreesA, sysA⟩, resultA, grantsA⟩ :=
    PointEncode.RISCV64.scheduledReference a ea pathA valueA
  obtain ⟨v, ⟨nextB, ranB, agreesB, sysB⟩, resultB, grantsB⟩ :=
    PointEncode.RISCV64.scheduledReference b eb pathB valueB
  exact ⟨u, v, nextA, nextB, events, count,
    by simpa only [Nat.add_zero] using insideA.embed envA tickA ranA,
    by simpa only [Nat.add_zero] using insideB.embed envB tickB ranB,
    agreesA, agreesB, sysA, sysB, resultA, resultB, grantsA, grantsB⟩

#print axioms admit
#print axioms paired

end Crypto.Ed25519.Sign.RISCV64.Encode

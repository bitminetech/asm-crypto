import Proofs.Ed25519Verify.RISCV64MulPair
import Proofs.Ed25519Sign.RISCV64Encode
import Proofs.Ed25519PointEncode.RISCV64Paired

namespace Crypto.Ed25519.Verify.RISCV64.Encode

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
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

abbrev encodeBase (base : Addr) := base + 0xdf0#64

structure ABI (base : Addr) (root entered : CPU) : Prop where
  pc : entered.pc = encodeBase base
  stack : entered.reg 2#5 = root.reg 2#5 - 720#64
  point : entered.reg 10#5 = entered.reg 2#5 + 384#64
  output : entered.reg 11#5 = entered.reg 2#5
  link : entered.reg 1#5 = base + 346#64

def linkedCode (base : Addr) (p : Addr) : Prop :=
  (⟨encodeBase base, 158⟩ : Region).Contains p ∨
    (FePow.RISCV64.entryRegion (PointEncode.RISCV64.powerBase (encodeBase base))).Contains p ∨
    (FePow.RISCV64.multiplierRegion (PointEncode.RISCV64.powerBase (encodeBase base))).Contains p ∨
    (PointEncode.RISCV64.freezeRegion (encodeBase base)).Contains p ∨
    (PointEncode.RISCV64.exponentRegion (encodeBase base)).Contains p

structure Layout (base : Addr) (root : CPU) (scope : BorrowScope) : Prop where
  stack : RAMWindow (rootFrame root).base 2000
  stackFits : 2000 ≤ (root.reg 2#5).toNat
  stackAligned : (root.reg 2#5).toNat % 16 = 0
  baseAligned : base.toNat % 8 = 0
  inside : ∀ {off n p}, off + n ≤ 1888 → (regionSlice (rootFrame root) off n).Contains p → scope.exclusive p
  code : ∀ p, linkedCode base p → scope.shared p
  separate : ∀ p, linkedCode base p → scope.exclusive p → False

private theorem reads {base root entered}
    (args : ABI base root entered)
    {p : Addr} (hit : PointEncode.RISCV64.readFootprint (encodeBase base) entered p) :
    linkedCode base p ∨ (regionSlice (rootFrame root) 1664 128).Contains p := by
  rcases hit with code | power | multiply | freeze | exponent | input
  · exact .inl (.inl code)
  · exact .inl (.inr (.inl power))
  · exact .inl (.inr (.inr (.inl multiply)))
  · exact .inl (.inr (.inr (.inr (.inl freeze))))
  · exact .inl (.inr (.inr (.inr (.inr exponent))))
  · right
    change (⟨entered.reg 10#5, 128⟩ : Region).Contains p at input
    rw [show 1664 = 1280 + 384 from rfl, slotSlice args.stack]
    simpa only [slot, args.point] using input

theorem geometry {base root entered} (a : ABI base root entered) :
    PointEncode.RISCV64.stackRegion entered = regionSlice (rootFrame root) 800 480 ∧
      PointEncode.RISCV64.inputRegion entered = regionSlice (rootFrame root) 1664 128 ∧
      PointEncode.RISCV64.outputRegion entered = regionSlice (rootFrame root) 1280 32 := by
  refine ⟨(childSlice a.stack (n := 480) (by decide)).symm, ?_, ?_⟩
  · rw [show 1664 = 1280 + 384 from rfl, slotSlice a.stack]
    simp only [slot, PointEncode.RISCV64.inputRegion, a.point]
  · rw [show 1280 = 1280 + 0 from rfl, slotSlice a.stack 0 32]
    simp only [slot, PointEncode.RISCV64.outputRegion, a.output,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem contained {base root entered scope} (layout : Layout base root scope)
    (args : ABI base root entered) : Contained (PointEncode.RISCV64.borrow (encodeBase base) entered) scope := by
  obtain ⟨frameSlot, pointSlot, destination⟩ := geometry args
  have outFit : 1280 + 32 ≤ 1888 := by decide
  have stack (p : Addr) (h : (PointEncode.RISCV64.stackRegion entered).Contains p) : scope.exclusive p :=
    layout.inside (by decide : 800 + 480 ≤ 1888) (frameSlot ▸ h)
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
    · exact .inr (layout.inside (by decide : 1664 + 128 ≤ 1888) (pointSlot ▸ h))
    · exact .inr (stack p h)
    · exact .inr (output p h)
  · intro p found
    exact found.elim (stack p) (output p)

def admit {base root entered scope} (layout : Layout base root scope)
    (args : ABI base root entered)
    (image : EncoderText (encodeBase base) entered)
    (inputValid : PointEncode.WellFormed (PointEncode.RISCV64.pointAt entered))
    (frame : ByteArea entered (rootFrame root).base 2000) :
    PointEncode.RISCV64.Call (encodeBase base) := by
  have frameSlot := (geometry args).1
  have pointSlot := (geometry args).2.1
  have destination := (geometry args).2.2
  have outArea : ByteArea entered (PointEncode.RISCV64.outputRegion entered).base 32 := by
    rw [destination]
    exact frame.slice (1280) 32 (by decide) (by decide) (by decide)
  have outFit : 1280 + 32 ≤ 1888 := by decide
  have available : (entered.reg 2#5).toNat = (root.reg 2#5).toNat - 720 := by
    rw [args.stack, BitVec.toNat_sub_of_le (Nat.le_trans (by decide : (720#64 : Addr).toNat ≤ 2000) layout.stackFits)]
    rfl
  have stackAccess : ByteArea entered (PointEncode.RISCV64.stackRegion entered).base 480 := by
    rw [frameSlot]
    exact frame.slice 800 480 (by decide) (by decide) (by decide)
  have pointAccess : ByteArea entered (PointEncode.RISCV64.inputRegion entered).base 128 := by
    rw [pointSlot]
    exact frame.slice 1664 128 (by decide) (by decide) (by decide)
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
    exact even_add (by have := layout.baseAligned; omega) 346 (by decide)
  · intro p inFrame read
    rw [frameSlot] at inFrame
    rcases reads args read with code | point
    · exact layout.separate p code (layout.inside (by decide : 800 + 480 ≤ 1888) inFrame)
    · exact regionSlices_disjoint _ 800 480 1664 128 layout.stack.noWrap (by decide) (by change 1792 ≤ 2000; decide) p ⟨inFrame, point⟩
  · intro p out read
    rw [destination] at out
    rcases reads args read with code | point
    · exact layout.separate p code (layout.inside outFit out)
    · exact regionSlices_disjoint _ _ 32 1664 128 layout.stack.noWrap (by decide)
        (by change 1792 ≤ 2000; decide) p ⟨out, point⟩
  · rw [frameSlot, destination]
    exact regionSlices_disjoint _ 800 480 1280 32 layout.stack.noWrap (by decide) (by change 1312 ≤ 2000; decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem paired {childBase parentA parentB} (a b : PointEncode.RISCV64.Call childBase)
    (same : PointEncode.RISCV64.SamePublic a.toInvocation b.toInvocation)
    (insideA : Contained (PointEncode.RISCV64.borrow childBase a.cpu) parentA)
    (insideB : Contained (PointEncode.RISCV64.borrow childBase b.cpu) parentB)
    (envA : Environment parentA) (envB : Environment parentB) (tickA tickB : Nat)
    (m n : Machine) (boardA : ScalarBoard m) (boardB : ScalarBoard n)
    (stateA : StateAgrees m a.cpu) (stateB : StateAgrees n b.cpu) :
    ∃ u v nextA nextB events, events.length ≤ PointEncode.RISCV64.instructionBound ∧
      Run envA tickA m a.cpu events nextA u ∧ Run envB tickB n b.cpu events nextB v ∧
      StateAgrees nextA u ∧ StateAgrees nextB v ∧
      SystemRegistersAgree m nextA ∧ SystemRegistersAgree n nextB ∧
      PointEncode.RISCV64.ReferenceResult a u ∧ PointEncode.RISCV64.ReferenceResult b v ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (PointEncode.RISCV64.borrow childBase a.cpu) (memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (PointEncode.RISCV64.borrow childBase b.cpu) (memoryEvent access)) := by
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

end Crypto.Ed25519.Verify.RISCV64.Encode

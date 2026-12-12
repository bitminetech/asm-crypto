import Proofs.Ed25519Sign.RISCV64Dispatch
import Proofs.Ed25519PointEncode.RISCV64Paired

namespace Crypto.Ed25519.Sign.RISCV64.Encode

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_slice)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (EncoderText)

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
def admit {base root entered scope} {slot : Slot} (layout : Layout base root scope)
    (args : ABI slot base root entered)
    (image : EncoderText (encodeBase base) entered)
    (inputValid : PointEncode.WellFormed (PointEncode.RISCV64.pointAt entered))
    (frame : ByteArea entered (rootFrame root).base 1952) :
    PointEncode.RISCV64.Call (encodeBase base) := by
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

#print axioms admit

end Crypto.Ed25519.Sign.RISCV64.Encode

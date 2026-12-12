import Proofs.Ed25519PublicKey.RISCV64QualifiedSchedule
import Proofs.Ed25519PointEncode.RISCV64Ambient
import Proofs.Ed25519PublicKey.ReferenceBridge

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.Poly1305.RISCV64 (aligned_add)
open FePow.RISCV64 (ByteArea)
open Crypto.X25519.Add.RISCV64 (memoryWords)

structure Layout (base : Addr) (s : CPU) : Prop where
  baseAligned : base.toNat % 8 = 0
  stackFits : 1664 ≤ (s.reg 2#5).toNat
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stack : ByteArea s (rootFrame s).base 1664
  seed : RAMWindow (seedRegion s).base 32
  seedAligned : (seedRegion s).base.toNat % 8 = 0
  seedRead : ∀ p, (seedRegion s).Contains p → s.mem.canRead p 1 = true
  output : RAMWindow (outputRegion s).base 32
  outputAligned : (outputRegion s).base.toNat % 8 = 0
  outputWrite : ∀ p, (outputRegion s).Contains p → s.mem.canWrite p 1 = true
  linkEven : (s.reg 1#5).toNat % 2 = 0
  stackOutput : (rootFrame s).Disjoint (outputRegion s)
  sharedSeparate : ∀ p, (scope base s).shared p → ¬(scope base s).exclusive p

theorem Layout.inside {base root} (layout : Layout base root) {off width}
    (fit : off + width ≤ 1664) {p} (inSlice : (regionSlice (rootFrame root) off width).Contains p) :
    (rootFrame root).Contains p :=
  regionSlice_inside _ _ _ layout.stack.ram.noWrap fit p inSlice

structure EncoderText (base : Addr) (s : CPU) where
  text : CallerText PointEncode.RISCV64.encodeInstructions base 158 s
  power : CallerText FePow.RISCV64.instructions (PointEncode.RISCV64.powerBase base) 196 s
  multiply : CallerText FeMul.RISCV64.instructions (PointEncode.RISCV64.multiplyBase base) 670 s
  freeze : CallerText Freeze.riscvInstructions (PointEncode.RISCV64.freezeBase base) 186 s
  exponent : RAMWindow (PointEncode.RISCV64.exponentRegion base).base 32
  exponentAligned : (PointEncode.RISCV64.exponentRegion base).base.toNat % 8 = 0
  exponentRead : ∀ p, (PointEncode.RISCV64.exponentRegion base).Contains p → s.mem.canRead p 1 = true
  literal : (memoryWords s (PointEncode.RISCV64.exponentRegion base).base).bytes = PointEncode.inverseExponent

structure EncodeABI (base : Addr) (s entered : CPU) : Prop where
  pc : entered.pc = encodeBase base
  stack : entered.reg 2#5 = s.reg 2#5 - 304#64
  point : entered.reg 10#5 = s.reg 2#5 - 304#64 + 64#64
  output : entered.reg 11#5 = s.reg 11#5
  link : entered.reg 1#5 = base + 62#64

private theorem EncoderText.reads {base root entered} (args : EncodeABI base root entered)
    {p : Addr} (hit : PointEncode.RISCV64.readFootprint (encodeBase base) entered p) :
    (scope base root).shared p ∨ (regionSlice (rootFrame root) 1424 128).Contains p := by
  have text (held : encodeShared base p) : (scope base root).shared p :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inr held))))))
  rcases hit with code | power | multiply | freeze | exponent | input
  · exact .inl (text (.inl code))
  · exact .inl (text (.inr (.inl power)))
  · exact .inl (text (.inr (.inr (.inl multiply))))
  · exact .inl (text (.inr (.inr (.inr (.inl freeze)))))
  · exact .inl (text (.inr (.inr (.inr (.inr exponent)))))
  · right
    change (⟨entered.reg 10#5, 128⟩ : Region).Contains p at input
    rw [args.point] at input
    rw [rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    have addr : root.reg 2#5 - 304#64 + 64#64 = root.reg 2#5 - BitVec.ofNat 64 (1664 - 1424) := by
      change root.reg 2#5 - 304#64 + 64#64 = root.reg 2#5 - 240#64
      bv_omega
    rwa [addr] at input

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def encodeCall {base root entered} (layout : Layout base root) (args : EncodeABI base root entered)
    (image : EncoderText (encodeBase base) entered)
    (inputValid : PointEncode.WellFormed (PointEncode.RISCV64.pointAt entered))
    (frame : ByteArea entered (rootFrame root).base 1664)
    (outputWrite : ∀ p, (outputRegion root).Contains p → entered.mem.canWrite p 1 = true) :
    PointEncode.RISCV64.Call (encodeBase base) := by
  have frameSlot : PointEncode.RISCV64.stackRegion entered = regionSlice (rootFrame root) 880 480 := by
    unfold PointEncode.RISCV64.stackRegion
    rw [args.stack, rootFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have pointSlot : PointEncode.RISCV64.inputRegion entered = regionSlice (rootFrame root) 1424 128 := by
    unfold PointEncode.RISCV64.inputRegion
    rw [args.point, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have destination : PointEncode.RISCV64.outputRegion entered = outputRegion root := by
    unfold PointEncode.RISCV64.outputRegion outputRegion
    rw [args.output]
  have available : (entered.reg 2#5).toNat = (root.reg 2#5).toNat - 304 := by
    rw [args.stack, BitVec.toNat_sub_of_le (Nat.le_trans (by decide : (304#64 : Addr).toNat ≤ 1664) layout.stackFits)]
    rfl
  have stackAccess : ByteArea entered (PointEncode.RISCV64.stackRegion entered).base 480 := by
    rw [frameSlot]
    exact frame.slice 880 480 (by decide) (by decide) (by decide)
  have pointAccess : ByteArea entered (PointEncode.RISCV64.inputRegion entered).base 128 := by
    rw [pointSlot]
    exact frame.slice 1424 128 (by decide) (by decide) (by decide)
  have alignment : (encodeBase base).toNat % 8 = 0 := by
    unfold encodeBase
    exact aligned_add _ _ layout.baseAligned (by decide)
  refine ⟨entered, args.pc, by omega, image.text, image.power, image.multiply, image.freeze, stackAccess,
    by rw [available]; have := layout.stackFits; omega,
    by rw [available]; have := layout.stackAligned; have := layout.stackFits; omega,
    pointAccess.ram, pointAccess.aligned, ?_, destination ▸ layout.output, destination ▸ layout.outputAligned,
    fun p loc => outputWrite p (destination ▸ loc), image.exponent, image.exponentAligned, image.exponentRead,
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
  · rw [args.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have := layout.baseAligned
    change (base.toNat + 62) % 2 = 0
    omega
  · intro p inFrame read
    rw [frameSlot] at inFrame
    rcases EncoderText.reads args read with code | point
    · exact layout.sharedSeparate p code (.inl (layout.inside (by decide : 880 + 480 ≤ 1664) inFrame))
    · exact regionSlices_disjoint _ 880 480 1424 128 layout.stack.ram.noWrap (by decide) (by change _ ≤ 1664; decide) p ⟨inFrame, point⟩
  · intro p out read
    rw [destination] at out
    rcases EncoderText.reads args read with code | point
    · exact layout.sharedSeparate p code (.inr out)
    · exact layout.stackOutput p ⟨layout.inside (by decide : 1424 + 128 ≤ 1664) point, out⟩
  · intro p h
    rw [frameSlot, destination] at h
    exact layout.stackOutput p ⟨layout.inside (by decide : 880 + 480 ≤ 1664) h.1, h.2⟩

structure MultiplierText (base : Addr) (s : CPU) where
  text : CallerText PointMul.RISCV64.instructions base 384 s
  add : CallerText PointAdd.RISCV64.instructions (PointMul.RISCV64.addBase base) 502 s
  double : CallerText PointDouble.RISCV64.instructions (PointMul.RISCV64.doubleBase base) 304 s
  addField : ∀ op, CallerText (PointAdd.RISCV64.childInstructions op)
    (PointAdd.RISCV64.childBase (PointMul.RISCV64.addBase base) op)
    (PointAdd.RISCV64.childRegion (PointMul.RISCV64.addBase base) op).bytes s
  doubleField : ∀ op, CallerText (PointDouble.RISCV64.childInstructions op)
    (PointDouble.RISCV64.childBase (PointMul.RISCV64.doubleBase base) op)
    (PointDouble.RISCV64.childRegion (PointMul.RISCV64.doubleBase base) op).bytes s
  coefficient : RAMWindow (PointMul.RISCV64.coefficientRegion base).base 32
  coefficientRead : ∀ p, (PointMul.RISCV64.coefficientRegion base).Contains p → s.mem.canRead p 1 = true
  coefficientLoaded : ∀ i : Fin 32,
    UInt8.ofBitVec (s.mem.read8 ((PointMul.RISCV64.coefficientRegion base).base + BitVec.ofNat 64 i.val)) =
      PointAdd.RISCV64.coefficientBytes[i.val]!

structure MultiplyABI (base : Addr) (s entered : CPU) : Prop where
  pc : entered.pc = mulBase base
  stack : entered.reg 2#5 = s.reg 2#5 - 304#64
  scalar : entered.reg 10#5 = s.reg 2#5 - 304#64
  point : entered.reg 11#5 = base + 6448#64
  result : entered.reg 12#5 = s.reg 2#5 - 304#64 + 64#64
  link : entered.reg 1#5 = base + 54#64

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
def multiplyCall {base root entered} (layout : Layout base root) (args : MultiplyABI base root entered)
    (image : MultiplierText (mulBase base) entered)
    (input : RAMWindow (basePointRegion base).base 128)
    (inputRead : ∀ p, (basePointRegion base).Contains p → entered.mem.canRead p 1 = true)
    (inputBytes : ∀ i : Fin 128, entered.mem.read8 ((basePointRegion base).base + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec)
    (frame : ByteArea entered (rootFrame root).base 1664) : PointMul.RISCV64.Call (mulBase base) := by
  have stackSlot : PointMul.RISCV64.stackRegion entered = regionSlice (rootFrame root) 112 1248 := by
    unfold PointMul.RISCV64.stackRegion
    rw [args.stack, rootFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have scalarSlot : PointMul.RISCV64.scalarRegion entered = regionSlice (rootFrame root) 1360 32 := by
    unfold PointMul.RISCV64.scalarRegion
    rw [args.scalar, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have pointSlot : PointMul.RISCV64.inputRegion entered = basePointRegion base := by
    unfold PointMul.RISCV64.inputRegion basePointRegion
    rw [args.point]
  have outSlot : PointMul.RISCV64.outputRegion entered = regionSlice (rootFrame root) 1424 128 := by
    unfold PointMul.RISCV64.outputRegion
    rw [args.result, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have sp : (entered.reg 2#5).toNat = (root.reg 2#5).toNat - 304 := by
    rw [args.stack, BitVec.toNat_sub_of_le (Nat.le_trans (by decide : (304#64 : Addr).toNat ≤ 1664) layout.stackFits)]
    rfl
  have stack : ByteArea entered (PointMul.RISCV64.stackRegion entered).base 1248 := by
    rw [stackSlot]
    exact frame.slice 112 1248 (by decide) (by decide) (by decide)
  have scalar : ByteArea entered (PointMul.RISCV64.scalarRegion entered).base 32 := by
    rw [scalarSlot]
    exact frame.slice 1360 32 (by decide) (by decide) (by decide)
  have out : ByteArea entered (PointMul.RISCV64.outputRegion entered).base 128 := by
    rw [outSlot]
    exact frame.slice 1424 128 (by decide) (by decide) (by decide)
  have reads (p : Addr) (read : PointMul.RISCV64.shared (mulBase base) entered p) :
      (scope base root).shared p ∨ (regionSlice (rootFrame root) 1360 32).Contains p := by
    rcases read with text | coefficient | scalarHit | point
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl text))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl coefficient)))))))
    · exact .inr (scalarSlot ▸ scalarHit)
    · exact .inl (.inr (.inr (.inl (pointSlot ▸ point))))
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
    exact aligned_add _ _ layout.baseAligned (by decide : (6448#64 : Addr).toNat % 8 = 0)
  · rw [args.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have := layout.baseAligned
    change (base.toNat + 54) % 2 = 0
    omega
  · intro p inStack read
    rw [stackSlot] at inStack
    rcases reads p read with shared | localScalar
    · exact layout.sharedSeparate p shared (.inl (layout.inside (by decide : 112 + 1248 ≤ 1664) inStack))
    · exact regionSlices_disjoint _ 112 1248 1360 32 layout.stack.ram.noWrap (by decide)
        (by change _ ≤ 1664; decide) p ⟨inStack, localScalar⟩
  · intro p inOutput read
    rw [outSlot] at inOutput
    rcases reads p read with shared | localScalar
    · exact layout.sharedSeparate p shared (.inl (layout.inside (by decide : 1424 + 128 ≤ 1664) inOutput))
    · exact regionSlices_disjoint _ 1360 32 1424 128 layout.stack.ram.noWrap (by decide)
        (by change _ ≤ 1664; decide) p ⟨localScalar, inOutput⟩
  · rw [stackSlot, outSlot]
    exact regionSlices_disjoint _ 112 1248 1424 128 layout.stack.ram.noWrap (by decide)
      (by change _ ≤ 1664; decide)

end Crypto.Ed25519.PublicKey.RISCV64.Qualified

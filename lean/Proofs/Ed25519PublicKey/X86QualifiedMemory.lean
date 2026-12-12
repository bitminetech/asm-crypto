import Proofs.Ed25519PublicKey.X86QualifiedExpand
import Proofs.Ed25519PublicKey.ReferenceBridge
import Proofs.Ed25519PointEncode.X86Ambient

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_valid stackRegion_slice)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)

structure MultiplyABI (base : Val) (root entered : Cpu) : Prop where
  pc : entered.rip = mulBase base
  live : entered.ms = none
  scalar : entered.regs.get .rdi = root.regs.get .rsp - 248#64
  point : entered.regs.get .rsi = base + 7352#64
  result : entered.regs.get .rdx = root.regs.get .rsp - 248#64 + 64#64
  stack : entered.regs.get .rsp = root.regs.get .rsp - 256#64
  link : entered.mem.readSize .q (entered.regs.get .rsp) = base + 53#64

structure MultiplierText (base : Val) (entered : Cpu) (auth : Authority) : Prop where
  text : PointMul.X86_64.TextLoaded base entered
  exec : ∀ p, PointMul.X86_64.textFootprint base p → auth.executable p
  wrapper : (⟨base, byteLength PointMul.X86_64.pointMulImage⟩ : Region).Valid
  add : (PointAdd.X86_64.wrapperRegion (PointMul.X86_64.addBase base)).Valid
  double : (PointDouble.X86_64.wrapperRegion (PointMul.X86_64.doubleBase base)).Valid
  addField : ∀ op, (PointAdd.X86_64.childRegion (PointMul.X86_64.addBase base) op).Valid
  doubleField : ∀ op, (PointDouble.X86_64.childRegion (PointMul.X86_64.doubleBase base) op).Valid
  coeff : (PointMul.X86_64.coefficientRegion base).Valid
  addAligned : (PointMul.X86_64.addBase base).toNat % 8 = 0
  coeffRead : ∀ p, (PointMul.X86_64.coefficientRegion base).Contains p → auth.readable p
  coeffLoaded : ∀ i : Fin 32,
    UInt8.ofBitVec (entered.mem.read ((PointMul.X86_64.coefficientRegion base).base + BitVec.ofNat 64 i.val)) =
      PointAdd.X86_64.coefficientBytes[i.val]!

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def multiplyCall {profile base root entered auth} (layout : Layout profile base root auth)
    (args : MultiplyABI base root entered) (image : MultiplierText (mulBase base) entered auth)
    (pointValid : (basePointRegion base).Valid)
    (pointRead : ∀ p, (basePointRegion base).Contains p → auth.readable p)
    (pointBytes : ∀ i : Fin 128, entered.mem.read ((basePointRegion base).base + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec) (linkCanonical : canonical (base + 53#64) = true) :
    PointMul.X86_64.Call (mulBase base) := by
  have frameRoot : (rootFrame root).Valid := stackRegion_valid _ _ layout.stackSpace
  have frame : PointMul.X86_64.stackRegion entered = regionSlice (rootFrame root) 0 1160 := by
    unfold PointMul.X86_64.stackRegion
    rw [args.stack, rootFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have ret : PointMul.X86_64.returnRegion entered = regionSlice (rootFrame root) 1160 8 := by
    unfold PointMul.X86_64.returnRegion
    rw [args.stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have scalar : PointMul.X86_64.scalarRegion entered = regionSlice (rootFrame root) 1168 32 := by
    unfold PointMul.X86_64.scalarRegion
    rw [args.scalar, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have point : PointMul.X86_64.inputRegion entered = basePointRegion base := by
    unfold PointMul.X86_64.inputRegion basePointRegion
    rw [args.point]
  have output : PointMul.X86_64.outputRegion entered = regionSlice (rootFrame root) 1232 128 := by
    unfold PointMul.X86_64.outputRegion
    rw [args.result, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have within (off n : Nat) (fit : off + n ≤ 1416) (p : Val)
      (held : (regionSlice (rootFrame root) off n).Contains p) : (rootFrame root).Contains p :=
    regionSlice_inside _ _ _ frameRoot fit p held
  have localValid (off n : Nat) (fit : off + n ≤ 1416) :
      (regionSlice (rootFrame root) off n).Valid := regionSlice_valid _ _ _ frameRoot fit
  have frameHeld (p : Val) (h : (PointMul.X86_64.stackRegion entered).Contains p) :
      (rootFrame root).Contains p := within 0 1160 (by decide) p (frame ▸ h)
  have outputHeld (p : Val) (h : (PointMul.X86_64.outputRegion entered).Contains p) :
      (rootFrame root).Contains p := within 1232 128 (by decide) p (output ▸ h)
  have readable (p : Val) (h : PointMul.X86_64.shared (mulBase base) entered p) :
      (scope profile base root).shared p ∨ (regionSlice (rootFrame root) 1160 8).Contains p ∨
        (regionSlice (rootFrame root) 1168 32).Contains p := by
    rcases h with text | coeff | link | k | input
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl text)))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl coeff))))))))
    · exact .inr (.inl (ret ▸ link))
    · exact .inr (.inr (scalar ▸ k))
    · exact .inl (.inr (.inr (.inl (point ▸ input))))
  have sp : (entered.regs.get .rsp).toNat = (root.regs.get .rsp).toNat - 256 := by
    rw [args.stack, BitVec.toNat_sub_of_le
      (Nat.le_trans (by decide : (256#64 : Val).toNat ≤ 1416) layout.stackSpace)]
    rfl
  have dst : (PointMul.X86_64.outputRegion entered).base = root.regs.get .rsp - 184#64 := by
    change entered.regs.get .rdx = _
    rw [args.result]
    bv_omega
  have exactPoint : PointAdd.X86_64.pointAt entered (PointMul.X86_64.inputRegion entered).base = basePointBytes := by
    rw [point]
    apply Vector.ext
    intro i hi
    simp only [PointAdd.X86_64.pointAt, Vector.getElem_ofFn, pointBytes ⟨i, hi⟩]
  refine ⟨entered, auth, args.pc, args.live, image.text, image.exec, image.wrapper,
    image.add, image.double, image.addField, image.doubleField, image.coeff, point ▸ pointValid,
    scalar ▸ localValid 1168 32 (by decide), output ▸ localValid 1232 128 (by decide),
    ret ▸ localValid 1160 8 (by decide),
    by rw [sp]; have := layout.stackSpace; omega,
    by rw [sp]; have := layout.stackSpace; have := layout.stackAligned; omega,
    image.addAligned, ?_, args.link.symm ▸ linkCanonical,
    fun p h => layout.canonical p ((mulIncluded layout.stackSpace args.stack args.scalar args.point args.result).1 p h),
    ?_, ?_, ?_, fun p h => layout.readStack p (frameHeld p h),
    fun p h => layout.writeStack p (frameHeld p h),
    fun p h => layout.readStack p (within 1160 8 (by decide) p (ret ▸ h)),
    fun p h => pointRead p (point ▸ h),
    fun p h => layout.readStack p (within 1168 32 (by decide) p (scalar ▸ h)),
    image.coeffRead, fun p h => layout.writeStack p (outputHeld p h),
    exactPoint.symm ▸ basePointBytes_formed, image.coeffLoaded⟩
  · rw [dst, BitVec.toNat_sub_of_le
      (Nat.le_trans (by decide : (184#64 : Val).toNat ≤ 1416) layout.stackSpace)]
    have := layout.stackSpace
    have := layout.stackAligned
    change ((root.regs.get .rsp).toNat - 184) % 8 = 0
    omega
  · intro p held read
    rcases readable p read with shared | link | k
    · exact layout.separate p shared (.inl (frameHeld p held))
    · exact regionSlices_disjoint _ 0 1160 1160 8 frameRoot
        (by decide) (by change _ ≤ 1416; decide) p ⟨frame ▸ held, link⟩
    · exact regionSlices_disjoint _ 0 1160 1168 32 frameRoot
        (by decide) (by change _ ≤ 1416; decide) p ⟨frame ▸ held, k⟩
  · intro p held read
    rcases readable p read with shared | link | k
    · exact layout.separate p shared (.inl (outputHeld p held))
    · exact regionSlices_disjoint _ 1160 8 1232 128 frameRoot
        (by decide) (by change _ ≤ 1416; decide) p ⟨link, output ▸ held⟩
    · exact regionSlices_disjoint _ 1168 32 1232 128 frameRoot
        (by decide) (by change _ ≤ 1416; decide) p ⟨k, output ▸ held⟩
  · intro p h
    exact regionSlices_disjoint _ 0 1160 1232 128 frameRoot
      (by decide) (by change _ ≤ 1416; decide) p ⟨frame ▸ h.1, output ▸ h.2⟩

open Crypto.X25519.Add.X86_64 (memoryWords)

structure EncodeABI (base : Val) (root entered : Cpu) : Prop where
  pc : entered.rip = encodeBase base
  live : entered.ms = none
  point : entered.regs.get .rdi = root.regs.get .rsp - 248#64 + 64#64
  result : entered.regs.get .rsi = root.regs.get .rsi
  stack : entered.regs.get .rsp = root.regs.get .rsp - 256#64
  link : entered.mem.readSize .q (entered.regs.get .rsp) = base + 66#64

abbrev EncoderExecutable (bytes : List (Array UInt8)) (address : Val) (auth : Authority) :=
  ∀ i < byteLength bytes, canonical (address + BitVec.ofNat 64 i) = true ∧
    auth.executable (address + BitVec.ofNat 64 i)

open PointEncode.X86_64 (encodeImage encoderRegion exponentRegion powerBase multiplyBase freezeBase)

structure EncoderText (base : Val) (s : Cpu) (auth : Authority) : Prop where
  root : loaded encodeImage base s
  rootExec : EncoderExecutable encodeImage base auth
  power : loaded FePow.X86_64.instructions (powerBase base) s
  powerExec : EncoderExecutable FePow.X86_64.instructions (powerBase base) auth
  multiply : loaded FePow.X86_64.childInstructions (multiplyBase base) s
  multiplyExec : EncoderExecutable FePow.X86_64.childInstructions (multiplyBase base) auth
  freeze : loaded Freeze.x86Instructions (freezeBase base) s
  freezeExec : EncoderExecutable Freeze.x86Instructions (freezeBase base) auth
  rootValid : (encoderRegion base).Valid
  powerValid : (FePow.X86_64.wrapperArea (powerBase base)).Valid
  multiplyValid : (FePow.X86_64.multiplierArea (powerBase base)).Valid
  freezeValid : (⟨freezeBase base, byteLength Freeze.x86Instructions⟩ : Region).Valid
  exponentValid : (exponentRegion base).Valid
  exponentRead : ∀ p, (exponentRegion base).Contains p → auth.readable p
  exponentAligned : (exponentRegion base).base.toNat % 8 = 0
  exponent : (memoryWords s (exponentRegion base).base).bytes = PointEncode.inverseExponent

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def encodeCall {profile base root entered auth} (layout : Layout profile base root auth)
    (args : EncodeABI base root entered) (image : EncoderText (encodeBase base) entered auth)
    (point : PointEncode.WellFormed (PointEncode.X86_64.pointAt entered))
    (linkCanonical : canonical (base + 66#64) = true)
    (outputValid : (outputRegion root).Valid)
    (outputWrite : ∀ p, (outputRegion root).Contains p → auth.writable p)
    (outputStack : (outputRegion root).Disjoint (rootFrame root)) :
    PointEncode.X86_64.Call (encodeBase base) := by
  have frameRoot : (rootFrame root).Valid := stackRegion_valid _ _ layout.stackSpace
  have frame : PointEncode.X86_64.stackRegion entered = regionSlice (rootFrame root) 768 392 := by
    unfold PointEncode.X86_64.stackRegion
    rw [args.stack, rootFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have ret : PointEncode.X86_64.returnRegion entered = regionSlice (rootFrame root) 1160 8 := by
    unfold PointEncode.X86_64.returnRegion
    rw [args.stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have input : PointEncode.X86_64.inputRegion entered = regionSlice (rootFrame root) 1232 128 := by
    unfold PointEncode.X86_64.inputRegion
    rw [args.point, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have output : PointEncode.X86_64.outputRegion entered = outputRegion root := by
    unfold PointEncode.X86_64.outputRegion outputRegion
    rw [args.result]
  have within (off n : Nat) (fit : off + n ≤ 1416) (p : Val)
      (held : (regionSlice (rootFrame root) off n).Contains p) : (rootFrame root).Contains p :=
    regionSlice_inside _ _ _ frameRoot fit p held
  have localValid (off n : Nat) (fit : off + n ≤ 1416) :
      (regionSlice (rootFrame root) off n).Valid := regionSlice_valid _ _ _ frameRoot fit
  have frameHeld (p : Val) (h : (PointEncode.X86_64.stackRegion entered).Contains p) :
      (rootFrame root).Contains p := within 768 392 (by decide) p (frame ▸ h)
  have readable (p : Val) (h : PointEncode.X86_64.readFootprint (encodeBase base) entered p) :
      (scope profile base root).shared p ∨ (regionSlice (rootFrame root) 1160 8).Contains p ∨
        (regionSlice (rootFrame root) 1232 128).Contains p := by
    have code (h : encodeShared base p) : (scope profile base root).shared p :=
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
    rcases h with rootCode | power | mul | freeze | exponent | link | pt
    · exact .inl (code (.inl rootCode))
    · exact .inl (code (.inr (.inl power)))
    · exact .inl (code (.inr (.inr (.inl mul))))
    · exact .inl (code (.inr (.inr (.inr (.inl freeze)))))
    · exact .inl (code (.inr (.inr (.inr (.inr exponent)))))
    · exact .inr (.inl (ret ▸ link))
    · exact .inr (.inr (input ▸ pt))
  have sp : (entered.regs.get .rsp).toNat = (root.regs.get .rsp).toNat - 256 := by
    rw [args.stack, BitVec.toNat_sub_of_le
      (Nat.le_trans (by decide : (256#64 : Val).toNat ≤ 1416) layout.stackSpace)]
    rfl
  have pt : (PointEncode.X86_64.inputRegion entered).base = root.regs.get .rsp - 184#64 := by
    change entered.regs.get .rdi = _
    rw [args.point]
    bv_omega
  refine ⟨entered, auth, args.pc, args.live, image.root, image.rootExec, image.power, image.powerExec,
    image.multiply, image.multiplyExec, image.freeze, image.freezeExec, image.rootValid,
    image.powerValid, image.multiplyValid, image.freezeValid, image.exponentValid,
    input ▸ localValid 1232 128 (by decide), output ▸ outputValid, ret ▸ localValid 1160 8 (by decide),
    by rw [sp]; have := layout.stackSpace; omega, args.link.symm ▸ linkCanonical,
    fun p h => layout.canonical p ((encodeIncluded layout.stackSpace args.stack args.point args.result).1 p h),
    ?_, ?_, ?_, fun p h => layout.readStack p (frameHeld p h),
    fun p h => layout.writeStack p (frameHeld p h),
    fun p h => layout.readStack p (within 1160 8 (by decide) p (ret ▸ h)),
    fun p h => layout.readStack p (within 1232 128 (by decide) p (input ▸ h)),
    image.exponentRead, fun p h => outputWrite p (output ▸ h), point, image.exponent,
    ?_, image.exponentAligned, by rw [sp]; have := layout.stackSpace; have := layout.stackAligned; omega⟩
  · intro p held read
    rcases readable p read with shared | link | k
    · exact layout.separate p shared (.inl (frameHeld p held))
    · exact regionSlices_disjoint _ 768 392 1160 8 frameRoot
        (by decide) (by change _ ≤ 1416; decide) p ⟨frame ▸ held, link⟩
    · exact regionSlices_disjoint _ 768 392 1232 128 frameRoot
        (by decide) (by change _ ≤ 1416; decide) p ⟨frame ▸ held, k⟩
  · intro p held read
    rcases readable p read with shared | link | k
    · exact layout.separate p shared (.inr (output ▸ held))
    · exact outputStack p ⟨output ▸ held, within 1160 8 (by decide) p link⟩
    · exact outputStack p ⟨output ▸ held, within 1232 128 (by decide) p k⟩
  · exact fun p h => outputStack p ⟨output ▸ h.2, frameHeld p h.1⟩
  · rw [pt, BitVec.toNat_sub_of_le
      (Nat.le_trans (by decide : (184#64 : Val).toNat ≤ 1416) layout.stackSpace)]
    have := layout.stackSpace
    have := layout.stackAligned
    change ((root.regs.get .rsp).toNat - 184) % 8 = 0
    omega

end Crypto.Ed25519.PublicKey.X86_64.Qualified

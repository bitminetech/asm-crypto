import Proofs.Secp256k1Decompress.ARMTables

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

open Crypto.Secp256k1.PointAdd (prime)

theorem Invocation.lift_child {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u) (ready : Ready false base s u) :
    LiftX.ARM64.Invocation (liftBase base) u := by
  obtain ⟨fr,src,dst⟩ := ready.lift_geometry
  have frameInside := regionSlice_inside (stackBuffer s) 0 480 c.stackRead.valid (by change 0 + 480 ≤ 736; decide)
  have resultInside := regionSlice_inside (stackBuffer s) 480 96 c.stackRead.valid (by change 480 + 96 ≤ 736; decide)
  have transferred := c.tables ready.frame
  have stack : u.sp = s.sp - 256#64 := by
    rw [ready.stack,local_base]
  have endOfFrame := frame_base_end (s.sp) 256 (by have := c.stackAvailable; omega)
  change (s.sp - 256#64).toNat + 256 = (s.sp).toNat at endOfFrame
  have capacity := c.stackAvailable
  have align := c.stackAlignment
  have localAligned : (localsArea s).base.toNat % 8 = 0 := by
    rw [local_base]
    have top := frame_base_end (s.sp) 256 (by omega)
    change (s.sp - 256#64).toNat + 256 = (s.sp).toNat at top
    omega
  have text := c.aligned
  have link : (u.readReg64 .lr).toNat % 4 = 0 := by
    rw [ready.link,BitVec.toNat_add]
    change (base.toNat + 52) % 2^64 % 4 = 0
    omega
  exact {
    start := ready.pc
    aligned := by unfold liftBase; rw [BitVec.toNat_add]; change (base.toNat + 2768) % 2^64 % 4 = 0; omega
    live := ready.live
    stackAvailable := by rw [stack]; omega
    stackAlignment := by rw [stack]; omega
    returnAlignment := link
    inputAlignment := by rw [src]; exact c.inputAlignment
    outputAlignment := by rw [dst]; exact localAligned
    constantsAlignment := c.constantsAlignment
    sevenAlignment := c.sevenAlignment
    exponentAlignment := c.exponentAlignment
    input := by rw [src]; exact retains_readable path _ c.input
    output := by rw [dst]; exact c.write_window path 480 96 (by change 480 + 96 ≤ 736; decide)
    resultReadable := by rw [dst]; exact c.read_window path 480 96 (by change 480 + 96 ≤ 736; decide)
    stackRead := by rw [fr]; exact c.read_window path 0 480 (by change 0 + 480 ≤ 736; decide)
    stackWrite := by rw [fr]; exact c.write_window path 0 480 (by change 0 + 480 ≤ 736; decide)
    table := retains_readable path _ c.table
    exponent := retains_readable path _ c.exponent
    seven := retains_readable path _ c.seven
    stackSeven := by rw [fr]; exact disjoint_subsets c.stackSeven frameInside (fun _ h => h)
    outputSeven := by rw [dst]; exact disjoint_subsets c.stackSeven resultInside (fun _ h => h)
    stackInput := by rw [fr,src]; exact disjoint_subsets c.stackInput frameInside (fun _ h => h)
    stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ 0 480 480 96 c.stackRead.valid (by decide) (by change 480 + 96 ≤ 736; decide)
    stackTable := by rw [fr]; exact disjoint_subsets c.stackTable frameInside (fun _ h => h)
    stackExponent := by rw [fr]; exact disjoint_subsets c.stackExponent frameInside (fun _ h => h)
    outputTable := by rw [dst]; exact disjoint_subsets c.stackTable resultInside (fun _ h => h)
    outputExponent := by rw [dst]; exact disjoint_subsets c.stackExponent resultInside (fun _ h => h)
    separated := by rw [dst,src]; exact disjoint_subsets c.stackInput resultInside (fun _ h => h)
    powerCodeValid := c.powerCodeValid
    multiplyCodeValid := c.multiplyCodeValid
    stackPowerCode := by rw [fr]; exact disjoint_subsets c.stackPowerCode frameInside (fun _ h => h)
    stackMultiplyCode := by rw [fr]; exact disjoint_subsets c.stackMultiplyCode frameInside (fun _ h => h)
    loaded := fun r => path.keeps_code (c.loaded (.lift r))
    primeWord := transferred.primeWord
    inverseWord := transferred.inverseWord
    oneWord := transferred.oneWord
    rSquared := transferred.rSquared
    sevenWord := transferred.sevenWord
    exponentWord := transferred.exponentWord
  }

theorem Invocation.affine_child {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u) (ready : Ready true base s u)
    (bounded : ∀ i : Fin 3, (readLimbs u.mem ((projective s).base + BitVec.ofNat 64 (32 * i.val))).value < prime) :
    PointAffine.ARM64.Invocation (affineBase base) u := by
  obtain ⟨fr,src,dst⟩ := ready.affine_geometry
  have frameInside := regionSlice_inside (stackBuffer s) 144 336 c.stackRead.valid (by change 144 + 336 ≤ 736; decide)
  have resultInside := regionSlice_inside (stackBuffer s) 576 64 c.stackRead.valid (by change 576 + 64 ≤ 736; decide)
  have transferred := c.tables ready.frame
  have stack : u.sp = s.sp - 256#64 := by
    rw [ready.stack,local_base]
  have endOfFrame := frame_base_end (s.sp) 256 (by have := c.stackAvailable; omega)
  change (s.sp - 256#64).toNat + 256 = (s.sp).toNat at endOfFrame
  have capacity := c.stackAvailable
  have align := c.stackAlignment
  have localAligned : (localsArea s).base.toNat % 8 = 0 := by
    rw [local_base]
    have top := frame_base_end (s.sp) 256 (by omega)
    change (s.sp - 256#64).toNat + 256 = (s.sp).toNat at top
    omega
  have text := c.aligned
  have link : (u.readReg64 .lr).toNat % 4 = 0 := by
    rw [ready.link,BitVec.toNat_add]
    change (base.toNat + 68) % 2^64 % 4 = 0
    omega
  exact {
    start := ready.pc
    live := ready.live
    stackAvailable := by rw [stack]; omega
    stackAlignment := by rw [stack]; omega
    returnAlignment := link
    inputAlignment := by rw [src]; exact localAligned
    outputAlignment := by
        rw [dst]
        have eq : (coordinatesArea s).base = (localsArea s).base + 96#64 := by
          unfold coordinatesArea localsArea regionSlice
          rw [BitVec.add_assoc]; rfl
        rw [eq,BitVec.toNat_add]
        change ((localsArea s).base.toNat + 96) % 2^64 % 8 = 0; omega
    constantsAlignment := c.affineConstantsAlignment
    exponentAlignment := c.affineExponentAlignment
    input := by rw [src]; exact c.read_window path 480 96 (by change 480 + 96 ≤ 736; decide)
    output := by rw [dst]; exact c.write_window path 576 64 (by change 576 + 64 ≤ 736; decide)
    resultReadable := by rw [dst]; exact c.read_window path 576 64 (by change 576 + 64 ≤ 736; decide)
    stackRead := by rw [fr]; exact c.read_window path 144 336 (by change 144 + 336 ≤ 736; decide)
    stackWrite := by rw [fr]; exact c.write_window path 144 336 (by change 144 + 336 ≤ 736; decide)
    table := retains_readable path _ c.affineTable
    exponent := retains_readable path _ c.affineExponent
    stackInput := by rw [fr,src]; exact regionSlices_disjoint _ 144 336 480 96 c.stackRead.valid (by decide) (by change 480 + 96 ≤ 736; decide)
    stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ 144 336 576 64 c.stackRead.valid (by decide) (by change 576 + 64 ≤ 736; decide)
    stackTable := by rw [fr]; exact disjoint_subsets c.affineStackTable frameInside (fun _ h => h)
    stackExponent := by rw [fr]; exact disjoint_subsets c.affineStackExponent frameInside (fun _ h => h)
    outputTable := by rw [dst]; exact disjoint_subsets c.affineStackTable resultInside (fun _ h => h)
    outputExponent := by rw [dst]; exact disjoint_subsets c.affineStackExponent resultInside (fun _ h => h)
    separated := by rw [dst,src]; exact fun p h => (regionSlices_disjoint _ 480 96 576 64 c.stackRead.valid (by decide) (by change 576 + 64 ≤ 736; decide)) p ⟨h.2,h.1⟩
    powerCodeValid := c.affinePowerCodeValid
    multiplyCodeValid := c.affineMultiplyCodeValid
    stackPowerCode := by rw [fr]; exact disjoint_subsets c.affineStackPowerCode frameInside (fun _ h => h)
    stackMultiplyCode := by rw [fr]; exact disjoint_subsets c.affineStackMultiplyCode frameInside (fun _ h => h)
    loaded := fun r => path.keeps_code (c.loaded (.affine r))
    primeWord := transferred.affinePrimeWord
    inverseWord := transferred.affineInverseWord
    oneWord := transferred.affineOneWord
    exponentWord := transferred.affineExponentWord
    canonical := by rw [src]; exact bounded
  }

end Crypto.Secp256k1.Decompress.ARM64

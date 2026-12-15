import Proofs.Secp256k1ECDH.ARMLoadTables

namespace Crypto.Secp256k1.ECDH.ARM64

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

theorem LiftRequirements.lift_child {base : BitVec 64} {s : State} (c : LiftRequirements base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u) (ready : LoadStarted base s u) (outside : sameOutside s u) :
    LiftX.ARM64.Invocation (liftBase base) u := by
  obtain ⟨fr,src,dst⟩ := ready.lift_geometry
  have frameInside := regionSlice_inside (stackBuffer s) 448 480 c.stackRead.valid (by change 448 + 480 ≤ 1312; decide)
  have resultInside := regionSlice_inside (stackBuffer s) 960 96 c.stackRead.valid (by change 960 + 96 ≤ 1312; decide)
  have transferred := c.tables outside
  have stack : u.sp = s.sp - 384#64 := ready.stack
  have endOfFrame := frame_base_end (s.sp) 384 (by have := c.stackAvailable; omega)
  change (s.sp - 384#64).toNat + 384 = (s.sp).toNat at endOfFrame
  have capacity := c.stackAvailable
  have align := c.stackAlignment
  have localAligned : (projective s).base.toNat % 8 = 0 := by
    rw [projective_base, BitVec.toNat_add]
    have top := frame_base_end (s.sp) 384 (by omega)
    change (s.sp - 384#64).toNat + 384 = (s.sp).toNat at top
    change ((s.sp - 384#64).toNat + 32) % 2^64 % 8 = 0
    omega
  have text := c.aligned
  have link : (u.readReg64 .lr).toNat % 4 = 0 := by
    rw [ready.link,BitVec.toNat_add]
    change (base.toNat + 56) % 2^64 % 4 = 0
    omega
  exact {
    start := ready.pc
    aligned := by unfold liftBase; rw [BitVec.toNat_add]; change (base.toNat + 2576) % 2^64 % 4 = 0; omega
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
    output := by rw [dst]; exact c.write_window path 960 96 (by change 960 + 96 ≤ 1312; decide)
    resultReadable := by rw [dst]; exact c.read_window path 960 96 (by change 960 + 96 ≤ 1312; decide)
    stackRead := by rw [fr]; exact c.read_window path 448 480 (by change 448 + 480 ≤ 1312; decide)
    stackWrite := by rw [fr]; exact c.write_window path 448 480 (by change 448 + 480 ≤ 1312; decide)
    table := retains_readable path _ c.table
    exponent := retains_readable path _ c.exponent
    seven := retains_readable path _ c.seven
    stackSeven := by rw [fr]; exact disjoint_subsets c.stackSeven frameInside (fun _ h => h)
    outputSeven := by rw [dst]; exact disjoint_subsets c.stackSeven resultInside (fun _ h => h)
    stackInput := by rw [fr,src]; exact disjoint_subsets c.stackInput frameInside (fun _ h => h)
    stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ 448 480 960 96 c.stackRead.valid (by decide) (by change 960 + 96 ≤ 1312; decide)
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


end Crypto.Secp256k1.ECDH.ARM64

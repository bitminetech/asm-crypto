import Proofs.Secp256k1Decompress.X86Tables

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

open Crypto.Secp256k1.PointAdd (prime)

theorem Invocation.lift_child {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr}
    (path : LinkedReplay (family base) a s tr u) (ready : Ready false base s u) :
    LiftX.X86_64.Invocation (liftBase base) a u := by
  obtain ⟨fr,src,dst,ret⟩ := ready.lift_geometry
  have frameInside := regionSlice_inside (stackBuffer s) 0 464 c.stackRead.extent (by change 0 + 464 ≤ 688; decide)
  have resultInside := regionSlice_inside (stackBuffer s) 472 96 c.stackRead.extent (by change 472 + 96 ≤ 688; decide)
  have transferred := c.tables ready.frame
  have stack : u.regs.get .rsp = s.regs.get .rsp - 224#64 := by
    rw [ready.stack,local_base,BitVec.sub_sub]; rfl
  have endOfFrame := frame_base_end (s.regs.get .rsp) 224 (by have := c.stackAvailable; omega)
  change (s.regs.get .rsp - 224#64).toNat + 224 = (s.regs.get .rsp).toNat at endOfFrame
  have capacity := c.stackAvailable
  have align := c.stackAlignment
  have localAligned : (localsArea s).base.toNat % 8 = 0 := by
    rw [local_base]
    have top := frame_base_end (s.regs.get .rsp) 216 (by omega)
    change (s.regs.get .rsp - 216#64).toNat + 216 = (s.regs.get .rsp).toNat at top
    omega
  have link : u.mem.readSize .q (LiftX.X86_64.returnBuffer u).base = base + 34#64 := ready.link
  exact {
    pc := ready.pc
    live := ready.live
    stackAvailable := by rw [stack]; omega
    stackAlignment := by rw [stack]; omega
    returnCanonical := by rw [link]; exact c.liftLink
    powerCanonical := c.powerCanonical
    callReturn := c.callReturn
    callTarget := c.callTarget
    inputAligned := by rw [src]; exact c.inputAligned
    outputAligned := by rw [dst]; exact localAligned
    input := by rw [src]; exact c.input
    output := by rw [dst]; exact c.write_window 472 96 (by change 472 + 96 ≤ 688; decide)
    outputRead := by rw [dst]; exact c.read_window 472 96 (by change 472 + 96 ≤ 688; decide)
    stackRead := by rw [fr]; exact c.read_window 0 464 (by change 0 + 464 ≤ 688; decide)
    stackWrite := by rw [fr]; exact c.write_window 0 464 (by change 0 + 464 ≤ 688; decide)
    returns := by rw [ret]; exact c.read_window 464 8 (by change 464 + 8 ≤ 688; decide)
    table := c.table
    exp := c.exp
    seven := c.seven
    stackSeven := by rw [fr]; exact disjoint_subsets c.stackSeven frameInside (fun _ h => h)
    outputSeven := by rw [dst]; exact disjoint_subsets c.stackSeven resultInside (fun _ h => h)
    stackInput := by rw [fr,src]; exact disjoint_subsets c.stackInput frameInside (fun _ h => h)
    stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ 0 464 472 96 c.stackRead.extent (by decide) (by change 472 + 96 ≤ 688; decide)
    stackTable := by rw [fr]; exact disjoint_subsets c.stackTable frameInside (fun _ h => h)
    stackExponent := by rw [fr]; exact disjoint_subsets c.stackExponent frameInside (fun _ h => h)
    stackReturn := by rw [fr,ret]; exact regionSlices_disjoint _ 0 464 464 8 c.stackRead.extent (by decide) (by change 464 + 8 ≤ 688; decide)
    outputReturn := by rw [dst,ret]; exact fun p h => (regionSlices_disjoint _ 464 8 472 96 c.stackRead.extent (by decide) (by change 472 + 96 ≤ 688; decide)) p ⟨h.2,h.1⟩
    outputTable := by rw [dst]; exact disjoint_subsets c.stackTable resultInside (fun _ h => h)
    outputExponent := by rw [dst]; exact disjoint_subsets c.stackExponent resultInside (fun _ h => h)
    separated := by rw [dst,src]; exact disjoint_subsets c.stackInput resultInside (fun _ h => h)
    code := fun r => path.keeps_code (c.access (.lift r)) (c.code (.lift r))
    access := fun r => c.access (.lift r)
    powerCodeValid := c.powerCodeValid
    multiplyCodeValid := c.multiplyCodeValid
    primeWord := transferred.primeWord
    inverseWord := transferred.inverseWord
    oneWord := transferred.oneWord
    rSquared := transferred.rSquared
    sevenWord := transferred.sevenWord
    exponentWord := transferred.exponentWord
  }

theorem Invocation.affine_child {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr}
    (path : LinkedReplay (family base) a s tr u) (ready : Ready true base s u)
    (bounded : ∀ i : Fin 3, (readLimbs u.mem ((projective s).base + BitVec.ofNat 64 (32 * i.val))).value < prime) :
    PointAffine.X86_64.Invocation (affineBase base) a u := by
  obtain ⟨fr,src,dst,ret⟩ := ready.affine_geometry
  have frameInside := regionSlice_inside (stackBuffer s) 128 336 c.stackRead.extent (by change 128 + 336 ≤ 688; decide)
  have resultInside := regionSlice_inside (stackBuffer s) 568 64 c.stackRead.extent (by change 568 + 64 ≤ 688; decide)
  have transferred := c.tables ready.frame
  have stack : u.regs.get .rsp = s.regs.get .rsp - 224#64 := by
    rw [ready.stack,local_base,BitVec.sub_sub]; rfl
  have endOfFrame := frame_base_end (s.regs.get .rsp) 224 (by have := c.stackAvailable; omega)
  change (s.regs.get .rsp - 224#64).toNat + 224 = (s.regs.get .rsp).toNat at endOfFrame
  have capacity := c.stackAvailable
  have align := c.stackAlignment
  have localAligned : (localsArea s).base.toNat % 8 = 0 := by
    rw [local_base]
    have top := frame_base_end (s.regs.get .rsp) 216 (by omega)
    change (s.regs.get .rsp - 216#64).toNat + 216 = (s.regs.get .rsp).toNat at top
    omega
  have link : u.mem.readSize .q (PointAffine.X86_64.returnBuffer u).base = base + 56#64 := ready.link
  exact {
    pc := ready.pc
    live := ready.live
    stackAvailable := by rw [stack]; omega
    stackAlignment := by rw [stack]; omega
    returnCanonical := by rw [link]; exact c.affineLink
    powerCanonical := c.affinePowerCanonical
    powerReturnCanonical := c.affinePowerReturnCanonical
    input := by rw [src]; exact c.read_window 472 96 (by change 472 + 96 ≤ 688; decide)
    output := by rw [dst]; exact c.write_window 568 64 (by change 568 + 64 ≤ 688; decide)
    outputRead := by rw [dst]; exact c.read_window 568 64 (by change 568 + 64 ≤ 688; decide)
    stackRead := by rw [fr]; exact c.read_window 128 336 (by change 128 + 336 ≤ 688; decide)
    stackWrite := by rw [fr]; exact c.write_window 128 336 (by change 128 + 336 ≤ 688; decide)
    returns := by rw [ret]; exact c.read_window 464 8 (by change 464 + 8 ≤ 688; decide)
    table := c.affineTable
    exp := c.affineExp
    stackInput := by rw [fr,src]; exact regionSlices_disjoint _ 128 336 472 96 c.stackRead.extent (by decide) (by change 472 + 96 ≤ 688; decide)
    stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ 128 336 568 64 c.stackRead.extent (by decide) (by change 568 + 64 ≤ 688; decide)
    stackTable := by rw [fr]; exact disjoint_subsets c.affineStackTable frameInside (fun _ h => h)
    stackExponent := by rw [fr]; exact disjoint_subsets c.affineStackExponent frameInside (fun _ h => h)
    stackReturn := by rw [fr,ret]; exact regionSlices_disjoint _ 128 336 464 8 c.stackRead.extent (by decide) (by change 464 + 8 ≤ 688; decide)
    outputReturn := by rw [dst,ret]; exact fun p h => (regionSlices_disjoint _ 464 8 568 64 c.stackRead.extent (by decide) (by change 568 + 64 ≤ 688; decide)) p ⟨h.2,h.1⟩
    outputTable := by rw [dst]; exact disjoint_subsets c.affineStackTable resultInside (fun _ h => h)
    outputExponent := by rw [dst]; exact disjoint_subsets c.affineStackExponent resultInside (fun _ h => h)
    separated := by rw [dst,src]; exact fun p h => (regionSlices_disjoint _ 472 96 568 64 c.stackRead.extent (by decide) (by change 568 + 64 ≤ 688; decide)) p ⟨h.2,h.1⟩
    code := fun r => path.keeps_code (c.access (.affine r)) (c.code (.affine r))
    access := fun r => c.access (.affine r)
    powerCodeValid := c.affinePowerCodeValid
    multiplyCodeValid := c.affineMultiplyCodeValid
    primeWord := transferred.affinePrimeWord
    inverseWord := transferred.affineInverseWord
    oneWord := transferred.affineOneWord
    exponentWord := transferred.affineExponentWord
    canonical := by rw [src]; exact bounded
  }

end Crypto.Secp256k1.Decompress.X86_64

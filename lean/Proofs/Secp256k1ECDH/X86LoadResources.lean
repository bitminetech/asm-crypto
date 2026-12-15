import Proofs.Secp256k1ECDH.X86LoadTables

namespace Crypto.Secp256k1.ECDH.X86_64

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

theorem LiftRequirements.lift_child {base : BitVec 64} {a : Authority} {s : Cpu} (c : LiftRequirements base a s) {u : Cpu} {tr}
    (path : LinkedReplay (family base) a s tr u) (ready : LoadStarted base s u) (outside : sameOutside s u) :
    LiftX.X86_64.Invocation (liftBase base) a u := by
  obtain ⟨fr,src,dst,ret⟩ := ready.lift_geometry
  have frameInside := regionSlice_inside (stackBuffer s) 448 464 c.stackRead.extent (by change 448 + 464 ≤ 1264; decide)
  have resultInside := regionSlice_inside (stackBuffer s) 952 96 c.stackRead.extent (by change 952 + 96 ≤ 1264; decide)
  have transferred := c.tables outside
  have stack : u.regs.get .rsp = s.regs.get .rsp - 352#64 := ready.stack
  have endOfFrame := frame_base_end (s.regs.get .rsp) 352 (by have := c.stackAvailable; omega)
  change (s.regs.get .rsp - 352#64).toNat + 352 = (s.regs.get .rsp).toNat at endOfFrame
  have capacity := c.stackAvailable
  have align := c.stackAlignment
  have localAligned : (projective s).base.toNat % 8 = 0 := by
    rw [projective_base, BitVec.toNat_add]
    have top := frame_base_end (s.regs.get .rsp) 344 (by omega)
    change (s.regs.get .rsp - 344#64).toNat + 344 = (s.regs.get .rsp).toNat at top
    change ((s.regs.get .rsp - 344#64).toNat + 32) % 2^64 % 8 = 0
    omega
  have link : u.mem.readSize .q (LiftX.X86_64.returnBuffer u).base = base + 39#64 := ready.link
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
    output := by rw [dst]; exact c.write_window 952 96 (by change 952 + 96 ≤ 1264; decide)
    outputRead := by rw [dst]; exact c.read_window 952 96 (by change 952 + 96 ≤ 1264; decide)
    stackRead := by rw [fr]; exact c.read_window 448 464 (by change 448 + 464 ≤ 1264; decide)
    stackWrite := by rw [fr]; exact c.write_window 448 464 (by change 448 + 464 ≤ 1264; decide)
    returns := by rw [ret]; exact c.read_window 912 8 (by change 912 + 8 ≤ 1264; decide)
    table := c.table
    exp := c.exp
    seven := c.seven
    stackSeven := by rw [fr]; exact disjoint_subsets c.stackSeven frameInside (fun _ h => h)
    outputSeven := by rw [dst]; exact disjoint_subsets c.stackSeven resultInside (fun _ h => h)
    stackInput := by rw [fr,src]; exact disjoint_subsets c.stackInput frameInside (fun _ h => h)
    stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ 448 464 952 96 c.stackRead.extent (by decide) (by change 952 + 96 ≤ 1264; decide)
    stackTable := by rw [fr]; exact disjoint_subsets c.stackTable frameInside (fun _ h => h)
    stackExponent := by rw [fr]; exact disjoint_subsets c.stackExponent frameInside (fun _ h => h)
    stackReturn := by rw [fr,ret]; exact regionSlices_disjoint _ 448 464 912 8 c.stackRead.extent (by decide) (by change 912 + 8 ≤ 1264; decide)
    outputReturn := by rw [dst,ret]; exact fun p h => (regionSlices_disjoint _ 912 8 952 96 c.stackRead.extent (by decide) (by change 952 + 96 ≤ 1264; decide)) p ⟨h.2,h.1⟩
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


end Crypto.Secp256k1.ECDH.X86_64

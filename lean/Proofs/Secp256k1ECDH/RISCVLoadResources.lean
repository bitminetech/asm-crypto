import Proofs.Secp256k1ECDH.RISCVLoadTables

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)

open Crypto.Secp256k1.PointAdd (prime)

theorem LiftRequirements.lift_child {base : BitVec 64} {s : CPU} (c : LiftRequirements base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u) (ready : LoadStarted base s u) (outside : sameOutside s u) :
    LiftX.RISCV64.Invocation (liftBase base) u := by
  obtain ⟨fr,src,dst⟩ := ready.lift_geometry
  have frameInside := regionSlice_inside (stackBuffer s) 448 544 c.stackRead.extent (by change 448 + 544 ≤ 1392; decide)
  have resultInside := regionSlice_inside (stackBuffer s) 1024 96 c.stackRead.extent (by change 1024 + 96 ≤ 1392; decide)
  have transferred := c.tables outside
  have stack : u.reg 2 = s.reg 2 - 400#64 := ready.sp
  have endOfFrame := frame_base_end (s.reg 2) 400 (by have := c.stackAvailable; omega)
  change (s.reg 2 - 400#64).toNat + 400 = (s.reg 2).toNat at endOfFrame
  have capacity := c.stackAvailable
  have align := c.stackAligned
  have text := c.aligned
  have link : (u.reg 1).toNat % 2 = 0 := by
    rw [ready.link,BitVec.toNat_add]
    change (base.toNat + 42) % 2^64 % 2 = 0
    omega
  exact {
    pc := ready.pc
    aligned := by unfold liftBase; rw [BitVec.toNat_add]; change (base.toNat + 5872) % 2^64 % 2 = 0; omega
    stackAvailable := by rw [stack]; omega
    stackAligned := by rw [stack]; omega
    returnAligned := link
    input := by rw [src]; exact retain_read path c.input
    output := by rw [dst]; exact c.write_window path 1024 96 (by decide) (by change 1024 + 96 ≤ 1392; decide)
    outputRead := by rw [dst]; exact c.read_window path 1024 96 (by decide) (by change 1024 + 96 ≤ 1392; decide)
    stackRead := by rw [fr]; exact c.read_window path 448 544 (by decide) (by change 448 + 544 ≤ 1392; decide)
    stackWrite := by rw [fr]; exact c.write_window path 448 544 (by decide) (by change 448 + 544 ≤ 1392; decide)
    table := retain_read path c.table
    exp := retain_read path c.exp
    seven := retain_read path c.seven
    stackSeven := by rw [fr]; exact disjoint_subsets c.stackSeven frameInside (fun _ h => h)
    outputSeven := by rw [dst]; exact disjoint_subsets c.stackSeven resultInside (fun _ h => h)
    stackInput := by rw [fr,src]; exact disjoint_subsets c.stackInput frameInside (fun _ h => h)
    stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ 448 544 1024 96 c.stackRead.extent (by decide) (by change 1024 + 96 ≤ 1392; decide)
    stackTable := by rw [fr]; exact disjoint_subsets c.stackTable frameInside (fun _ h => h)
    stackExponent := by rw [fr]; exact disjoint_subsets c.stackExponent frameInside (fun _ h => h)
    outputTable := by rw [dst]; exact disjoint_subsets c.stackTable resultInside (fun _ h => h)
    outputExponent := by rw [dst]; exact disjoint_subsets c.stackExponent resultInside (fun _ h => h)
    separated := by rw [dst,src]; exact disjoint_subsets c.stackInput resultInside (fun _ h => h)
    code := Loaded.restrict_lift (s := u) (path.keeps_code c.code)
    fieldExec := fun op => Replay.keeps_exec (images := imagesAt base) (r := Image.lift (.field op)) path (c.fieldExec op)
    wrapperExec := Replay.keeps_exec (images := imagesAt base) (r := Image.lift .wrapper) path c.wrapperExec
    codeExtent := c.codeExtent
    codeAligned := c.codeAligned
    codeExec := fun r => by
        have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions (·.x)
          (Crypto.Secp256k1.ModPow.RISCV64.codeRegion (LiftX.RISCV64.powerBase (liftBase base)) r).base
          (Crypto.Secp256k1.ModPow.RISCV64.codeRegion (LiftX.RISCV64.powerBase (liftBase base)) r).bytes
        simpa only [Arm64.Memory.canExec, same] using c.codeExec r
    primeWord := transferred.primeWord
    inverseWord := transferred.inverseWord
    oneWord := transferred.oneWord
    rSquared := transferred.rSquared
    sevenWord := transferred.sevenWord
    exponentWord := transferred.exponentWord
  }


end Crypto.Secp256k1.ECDH.RISCV64

import Proofs.Secp256k1Decompress.RISCVTables

namespace Crypto.Secp256k1.Decompress.RISCV64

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

theorem Invocation.lift_child {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u) (ready : Ready false base s u) :
    LiftX.RISCV64.Invocation (liftBase base) u := by
  obtain ⟨fr,src,dst⟩ := ready.lift_geometry
  have frameInside := regionSlice_inside (stackBuffer s) 0 544 c.stackRead.extent (by change 0 + 544 ≤ 816; decide)
  have resultInside := regionSlice_inside (stackBuffer s) 544 96 c.stackRead.extent (by change 544 + 96 ≤ 816; decide)
  have transferred := c.tables ready.frame
  have stack : u.reg 2 = s.reg 2 - 272#64 := by
    rw [ready.stack,local_base]
  have endOfFrame := frame_base_end (s.reg 2) 272 (by have := c.stackAvailable; omega)
  change (s.reg 2 - 272#64).toNat + 272 = (s.reg 2).toNat at endOfFrame
  have capacity := c.stackAvailable
  have align := c.stackAligned
  have text := c.aligned
  have link : (u.reg 1).toNat % 2 = 0 := by
    rw [ready.link,BitVec.toNat_add]
    change (base.toNat + 40) % 2^64 % 2 = 0
    omega
  exact {
    pc := ready.pc
    aligned := by unfold liftBase; rw [BitVec.toNat_add]; change (base.toNat + 6496) % 2^64 % 2 = 0; omega
    stackAvailable := by rw [stack]; omega
    stackAligned := by rw [stack]; omega
    returnAligned := link
    input := by rw [src]; exact retain_read path c.input
    output := by rw [dst]; exact c.write_window path 544 96 (by decide) (by change 544 + 96 ≤ 816; decide)
    outputRead := by rw [dst]; exact c.read_window path 544 96 (by decide) (by change 544 + 96 ≤ 816; decide)
    stackRead := by rw [fr]; exact c.read_window path 0 544 (by decide) (by change 0 + 544 ≤ 816; decide)
    stackWrite := by rw [fr]; exact c.write_window path 0 544 (by decide) (by change 0 + 544 ≤ 816; decide)
    table := retain_read path c.table
    exp := retain_read path c.exp
    seven := retain_read path c.seven
    stackSeven := by rw [fr]; exact disjoint_subsets c.stackSeven frameInside (fun _ h => h)
    outputSeven := by rw [dst]; exact disjoint_subsets c.stackSeven resultInside (fun _ h => h)
    stackInput := by rw [fr,src]; exact disjoint_subsets c.stackInput frameInside (fun _ h => h)
    stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ 0 544 544 96 c.stackRead.extent (by decide) (by change 544 + 96 ≤ 816; decide)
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

theorem Invocation.affine_child {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u) (ready : Ready true base s u)
    (bounded : ∀ i : Fin 3, (readLimbs u.mem ((projective s).base + BitVec.ofNat 64 (32 * i.val))).value < prime) :
    PointAffine.RISCV64.Invocation (affineBase base) u := by
  obtain ⟨fr,src,dst⟩ := ready.affine_geometry
  have frameInside := regionSlice_inside (stackBuffer s) 144 400 c.stackRead.extent (by change 144 + 400 ≤ 816; decide)
  have resultInside := regionSlice_inside (stackBuffer s) 640 64 c.stackRead.extent (by change 640 + 64 ≤ 816; decide)
  have transferred := c.tables ready.frame
  have stack : u.reg 2 = s.reg 2 - 272#64 := by
    rw [ready.stack,local_base]
  have endOfFrame := frame_base_end (s.reg 2) 272 (by have := c.stackAvailable; omega)
  change (s.reg 2 - 272#64).toNat + 272 = (s.reg 2).toNat at endOfFrame
  have capacity := c.stackAvailable
  have align := c.stackAligned
  have text := c.aligned
  have link : (u.reg 1).toNat % 2 = 0 := by
    rw [ready.link,BitVec.toNat_add]
    change (base.toNat + 52) % 2^64 % 2 = 0
    omega
  exact {
    pc := ready.pc
    stackAvailable := by rw [stack]; omega
    stackAligned := by rw [stack]; omega
    returnAligned := link
    input := by rw [src]; exact c.read_window path 544 96 (by decide) (by change 544 + 96 ≤ 816; decide)
    output := by rw [dst]; exact c.write_window path 640 64 (by decide) (by change 640 + 64 ≤ 816; decide)
    outputRead := by rw [dst]; exact c.read_window path 640 64 (by decide) (by change 640 + 64 ≤ 816; decide)
    stackRead := by rw [fr]; exact c.read_window path 144 400 (by decide) (by change 144 + 400 ≤ 816; decide)
    stackWrite := by rw [fr]; exact c.write_window path 144 400 (by decide) (by change 144 + 400 ≤ 816; decide)
    table := retain_read path c.affineTable
    exp := retain_read path c.affineExp
    stackInput := by rw [fr,src]; exact regionSlices_disjoint _ 144 400 544 96 c.stackRead.extent (by decide) (by change 544 + 96 ≤ 816; decide)
    stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ 144 400 640 64 c.stackRead.extent (by decide) (by change 640 + 64 ≤ 816; decide)
    stackTable := by rw [fr]; exact disjoint_subsets c.affineStackTable frameInside (fun _ h => h)
    stackExponent := by rw [fr]; exact disjoint_subsets c.affineStackExponent frameInside (fun _ h => h)
    outputTable := by rw [dst]; exact disjoint_subsets c.affineStackTable resultInside (fun _ h => h)
    outputExponent := by rw [dst]; exact disjoint_subsets c.affineStackExponent resultInside (fun _ h => h)
    separated := by rw [dst,src]; exact fun p h => (regionSlices_disjoint _ 544 96 640 64 c.stackRead.extent (by decide) (by change 640 + 64 ≤ 816; decide)) p ⟨h.2,h.1⟩
    code := Loaded.restrict_affine (s := u) (path.keeps_code c.code)
    wrapperExec := Replay.keeps_exec (images := imagesAt base) (r := Image.affine .wrapper) path c.affineWrapperExec
    codeExtent := c.affineCodeExtent
    codeAligned := c.affineCodeAligned
    codeExec := fun r => by
        have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions (·.x)
          (Crypto.Secp256k1.ModPow.RISCV64.codeRegion (PointAffine.RISCV64.powerBase (affineBase base)) r).base
          (Crypto.Secp256k1.ModPow.RISCV64.codeRegion (PointAffine.RISCV64.powerBase (affineBase base)) r).bytes
        simpa only [Arm64.Memory.canExec, same] using c.affineCodeExec r
    primeWord := transferred.affinePrimeWord
    inverseWord := transferred.affineInverseWord
    oneWord := transferred.affineOneWord
    exponentWord := transferred.affineExponentWord
    canonical := by rw [src]; exact bounded
  }

end Crypto.Secp256k1.Decompress.RISCV64

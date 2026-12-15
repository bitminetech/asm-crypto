import Proofs.Secp256k1PointMul.RISCVCall

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_inside)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

set_option maxHeartbeats 7000000

theorem Work.after_replay {base : Addr} {s t : CPU} {events}
    (w : Work base s) (path : Replay (imagesAt base) s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (stable : ∀ p, (tableAt base).Contains p → t.mem.cells p = s.mem.cells p) :
    Work base t := by
  have sameWorkspace : workspace t = workspace s := by simp only [workspace, stack]
  have read p (ok : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    have permit : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ok
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using path.keeps_access (.read p .byte) permit
  have write p : t.mem.canWrite p 1 = s.mem.canWrite p 1 := by
    unfold Arm64.Memory.canWrite
    exact allPerm_eq_of_perm path.keeps_permissions (fun perm => perm.w && !perm.x) p 1
  have prime := read_limbs_on w.table.valid stable 0 (by change 0 + 32 ≤ 304; decide)
  have coefficient := read_limbs_on w.table.valid stable 272 (by change 272 + 32 ≤ 304; decide)
  have inverse := read_word_on w.table.valid stable 32 (by change 32 + 8 ≤ 304; decide)
  refine ⟨by rw [stack]; exact w.capacity, by rw [stack]; exact w.aligned,
    ?_, ?_, ⟨w.table.valid, fun p h => read p (w.table.read p h)⟩,
    w.tableAligned, ?_, ?_, ?_, ?_, path.keeps_code w.loaded,
    fun i => path.keeps_exec (w.executable i)⟩
  · rw [sameWorkspace]
    exact ⟨w.readable.valid, fun p h => read p (w.readable.read p h)⟩
  · rw [sameWorkspace]
    exact ⟨w.writable.valid, fun p h => (write p).trans (w.writable.write p h)⟩
  · rw [sameWorkspace]
    exact w.apart
  · simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at prime
    exact (congrArg (·.value) prime).trans w.primeWord
  · exact (congrArg BitVec.toNat inverse).trans w.inverseWord
  · exact (congrArg (·.value) coefficient).trans w.coefficientWord


theorem Work.after_child {base : Addr} {s t : CPU} {events} {c : Child}
    (w : Work base s) (path : Replay (imagesAt base) s events t)
    (result : Returned base c s t) : Work base t := by
  apply w.after_replay path result.stack
  intro p table
  apply result.outside p
  · intro nested
    have h : nestedArea s = regionSlice (workspace s) 0 592 := by
      unfold nestedArea workspace
      rw [stackRegion_slice _ _ _ _ (by decide)]
      change (⟨s.reg 2#5 - 592#64, 592⟩ : Region) = ⟨s.reg 2#5 + 288#64 - 880#64, 592⟩
      congr 1
      bv_omega
    rw [h] at nested
    exact w.apart p ⟨regionSlice_inside _ _ _ w.readable.valid
      (by change 592 ≤ 880; decide) p nested, table⟩
  · intro inside
    have h : (⟨s.reg 2#5 + BitVec.ofNat 64 c.outOffset, 96⟩ : Region) =
        regionSlice (workspace s) (592 + c.outOffset) 96 := by
      unfold workspace
      rw [stackRegion_slice _ _ _ _ (by cases c <;> decide)]
      cases c
      · change (⟨s.reg 2#5 + 96#64, 96⟩ : Region) = ⟨s.reg 2#5 + 288#64 - 192#64, 96⟩
        congr 1
        bv_omega
      · change (⟨s.reg 2#5 + 0#64, 96⟩ : Region) = ⟨s.reg 2#5 + 288#64 - 288#64, 96⟩
        congr 1
        bv_omega
    rw [h] at inside
    exact w.apart p ⟨regionSlice_inside _ _ _ w.readable.valid
      (by cases c <;> change _ ≤ 880 <;> decide) p inside, table⟩

end Crypto.Secp256k1.PointMul.RISCV64

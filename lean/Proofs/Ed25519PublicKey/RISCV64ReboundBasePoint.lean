import Proofs.Ed25519PublicKey.CallerGeometry
import Proofs.Ed25519PublicKey.RISCV64ReboundPointAdmission
import Proofs.Ed25519PublicKey.RISCV64PointMulEntryView
import Proofs.Ed25519PublicKey.RISCV64NativeLocality
import Proofs.Ed25519PublicKey.LiteralPool

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (CallerGeometry basePoint linkedBasePoint linkedBasePoint_correct
  literalRegion stackAllocation)

private theorem borrowedReadOnly {P : Addr → Prop} {s t : CPU}
    (phase : BorrowedPhase P s t) (p : Addr)
    (readOnly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    t.mem.cells p = s.mem.cells p := by
  obtain ⟨events, path⟩ := phase
  have allowed : PermittedNativeTrace s events t := by
    clear readOnly
    induction path with
    | nil => exact .nil _
    | step one rest ih => exact .step _ one.permitted.permitted ih
  exact allowed.readOnly p readOnly

private theorem callerStackGap {s : CPU} (geometry : CallerGeometry .rvLinux s.pc
    (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)) (addr : Addr)
    (literal : (literalRegion .rvLinux s.pc .basePoint).Contains addr)
    (base : Addr) (offset bytes : Nat) (fits : offset + bytes ≤ 1664)
    (onStack : base = (stackAllocation .rvLinux (s.reg 2#5)).base + BitVec.ofNat 64 offset) :
    bytes ≤ (addr - base).toNat := by
  let off := (addr - base).toNat
  change bytes ≤ off
  by_contra! below
  have reconstruct := address_reconstruct base addr
  change base + BitVec.ofNat 64 off = addr at reconstruct
  rw [onStack, BitVec.add_assoc, ← BitVec.ofNat_add] at reconstruct
  have within : (stackAllocation .rvLinux (s.reg 2#5)).Contains addr := by
    rw [← reconstruct]
    exact caller_region_contains_offset _ geometry.stackValid (offset + off)
      (by change offset + off < 1664; omega)
  exact geometry.literalStack .basePoint addr ⟨literal, within⟩

private theorem basePool {s : CPU}
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (j : Fin 128) :
    (literalRegion .rvLinux s.pc .basePoint).Contains (s.pc + 6448#64 + BitVec.ofNat 64 j.val) :=
  caller_region_contains_offset _ (geometry.literalExtent .basePoint) j.val j.isLt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem reboundPoint_snapshot {s expanded : CPU} {seed : Vector UInt8 32}
    (dispatch : ReboundPointView s expanded seed)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)) :
    SnapshotDisjoint (mulEntryPointers (reboundPointEntry expanded)) 12#5 256 := by
  let ready := mulEntryPointers (reboundPointEntry expanded)
  have ptr : ready.reg 12#5 = s.pc + 6448#64 :=
    (mulEntryPointers_baseReg _).trans dispatch.table
  have saved : snapshotBase ready 256 = (stackAllocation .rvLinux (s.reg 2#5)).base + 1120#64 := by
    rw [snapshotBase, show ready.reg 2#5 = _ from mulEntryPointers_stack (reboundPointEntry expanded), dispatch.frame]
    change (s.reg 2#5 - 1664#64 + 864#64) + 256#64 = s.reg 2#5 - 1664#64 + 1120#64
    rw [BitVec.add_assoc]
    rfl
  intro i j
  change 128 ≤ (ready.reg 12#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
    snapshotBase ready 256).toNat
  rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact callerStackGap geometry _ (basePool geometry ⟨8 * i.val + j.val, by
    have := i.isLt
    have := j.isLt
    omega⟩) (snapshotBase ready 256) 1120 128 (by decide) saved

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem reboundPoint_basePoint {s expanded : CPU} {seed : Vector UInt8 32} {P : Addr → Prop}
    (path : BorrowedPhase P s (reboundPointEntry expanded))
    (dispatch : ReboundPointView s expanded seed)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ∀ j : Fin 128, ((s.mem.perm (s.pc + 6448#64 + BitVec.ofNat 64 j.val)).w &&
      !(s.mem.perm (s.pc + 6448#64 + BitVec.ofNat 64 j.val)).x) = false)
    (loaded : pointAt s (s.pc + 6448#64) = linkedBasePoint) :
    let ready := mulEntryPointers (reboundPointEntry expanded)
    (pointAt ready (ready.reg 12#5)).point = basePoint := by
  let call := reboundPointEntry expanded
  have ptr : call.reg 12#5 = s.pc + 6448#64 := dispatch.table
  have saved : savedBase call = (stackAllocation .rvLinux (s.reg 2#5)).base + 1248#64 := by
    rw [savedBase, show call.reg 2#5 = _ from dispatch.stack, BitVec.sub_sub]
    change s.reg 2#5 - 416#64 = s.reg 2#5 - 1664#64 + 1248#64
    rw [show 1664#64 = 416#64 + 1248#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have isolated (j : Fin 128) : 104 ≤ (call.reg 12#5 + BitVec.ofNat 64 j.val - savedBase call).toNat := by
    rw [ptr]
    exact callerStackGap geometry _ (basePool geometry j) (savedBase call) 1248 104 (by decide) saved
  have literal : pointAt call (s.pc + 6448#64) = pointAt s (s.pc + 6448#64) := by
    apply pointAt_agrees
    intro j
    let p := s.pc + 6448#64 + BitVec.ofNat 64 j.val
    exact borrowedReadOnly path p (rights j)
  dsimp only
  rw [mulEntryPointers_baseInput call isolated, ptr, literal, loaded, linkedBasePoint_correct]

end Crypto.Ed25519.PublicKey.RISCV64

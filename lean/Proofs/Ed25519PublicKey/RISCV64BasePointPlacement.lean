import Proofs.Ed25519PublicKey.RISCV64BorrowedPublicKey
import Proofs.Ed25519PublicKey.RISCV64NativeLocality
import Proofs.Ed25519PublicKey.RISCV64CallerArgumentGeometry
import Proofs.Ed25519PublicKey.CallerGeometry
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

attribute [local irreducible] publicKeyExpanded publicKeyMultiplyEntry mulEntryPointers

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

private theorem basePointer (s : CPU)
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s)) :
    (publicKeyMultiplyEntry s).reg 12#5 = s.pc + 6432#64 := by
  rw [(publicKeyMultiply_callArgs s).2.2.1, publicKey_afterExpand s expanded.returns, BitVec.add_assoc]
  rfl

private theorem multiplyStack (s : CPU)
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s)) :
    (publicKeyMultiplyEntry s).reg 2#5 = reservedStack s 192 :=
  (publicKeyMultiply_entryStack s).trans (expanded.stack.trans (publicKeyExpand_entryStack s))

private theorem basePool {s : CPU}
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (j : Fin 128) :
    (literalRegion .rvLinux s.pc .basePoint).Contains (s.pc + 6432#64 + BitVec.ofNat 64 j.val) :=
  caller_region_contains_offset _ (geometry.literalExtent .basePoint) j.val j.isLt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_snapshotPlacement (s : CPU)
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)) :
    SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256 := by
  let ready := mulEntryPointers (publicKeyMultiplyEntry s)
  have ptr : ready.reg 12#5 = s.pc + 6432#64 :=
    (mulEntryPointers_baseReg _).trans (basePointer s expanded)
  have saved : snapshotBase ready 256 = (stackAllocation .rvLinux (s.reg 2#5)).base + 1120#64 := by
    rw [snapshotBase, show ready.reg 2#5 = _ from mulEntryPointers_stack (publicKeyMultiplyEntry s),
      reservedStack, multiplyStack s expanded, reservedStack, BitVec.sub_sub]
    change s.reg 2#5 - 800#64 + 256#64 = s.reg 2#5 - 1664#64 + 1120#64
    rw [show 800#64 = 544#64 + 256#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel,
      show 1664#64 = 544#64 + 1120#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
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
theorem publicKey_basePointPlacementFromPath (s : CPU)
    (path : BorrowedPhase (publicKeyScope s).protected s (publicKeyMultiplyEntry s))
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (loaded : pointAt s (s.pc + 6432#64) = linkedBasePoint) :
    let ready := mulEntryPointers (publicKeyMultiplyEntry s)
    (pointAt ready (ready.reg 12#5)).point = basePoint := by
  let call := publicKeyMultiplyEntry s
  have ptr : call.reg 12#5 = s.pc + 6432#64 := basePointer s expanded
  have saved : savedBase call = (stackAllocation .rvLinux (s.reg 2#5)).base + 1248#64 := by
    rw [savedBase, show call.reg 2#5 = _ from multiplyStack s expanded, reservedStack, BitVec.sub_sub]
    change s.reg 2#5 - 416#64 = s.reg 2#5 - 1664#64 + 1248#64
    rw [show 1664#64 = 416#64 + 1248#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have isolated (j : Fin 128) : 104 ≤ (call.reg 12#5 + BitVec.ofNat 64 j.val - savedBase call).toNat := by
    rw [ptr]
    exact callerStackGap geometry _ (basePool geometry j) (savedBase call) 1248 104 (by decide) saved
  have literal : pointAt call (s.pc + 6432#64) = pointAt s (s.pc + 6432#64) := by
    apply pointAt_agrees
    intro j
    let p := s.pc + 6432#64 + BitVec.ofNat 64 j.val
    have readOnly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      cases writable : ((s.mem.perm p).w && !(s.mem.perm p).x)
      · rfl
      · exact (geometry.separates p (.inr (.inl ⟨.basePoint, basePool geometry j⟩)) (rights.write p writable)).elim
    exact borrowedReadOnly path p readOnly
  dsimp only
  rw [mulEntryPointers_baseInput call isolated, ptr, literal, loaded, linkedBasePoint_correct]

theorem publicKey_basePointPlacement (s : CPU) (seed : Vector UInt8 32)
    (placement : PublicKeyPlacement s) (expand : ExpandInvocation (publicKeyExpandEntry s) seed)
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (loaded : pointAt s (s.pc + 6432#64) = linkedBasePoint) :
    let ready := mulEntryPointers (publicKeyMultiplyEntry s)
    (pointAt ready (ready.reg 12#5)).point = basePoint :=
  publicKey_basePointPlacementFromPath s (publicKey_borrowedToMultiply placement expand rights)
    expanded geometry rights loaded

end Crypto.Ed25519.PublicKey.RISCV64

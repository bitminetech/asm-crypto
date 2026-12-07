import Proofs.Ed25519PublicKey.RISCV64ReboundPointLoopMemory
import Proofs.Ed25519PublicKey.RISCV64PointMulSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (reservedStack)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem reboundPointLoop_entry {root expanded : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (dispatch : ReboundPointView root expanded seed)
    (entry : PointMulEntryMemory (reboundPointEntry expanded))
    (start : BorrowedPhase scope.protected root (reboundPointEntry expanded))
    (rights : ScopedPermissions scope root.mem)
    (memory : PointRoundMemory (root.pc + 2752#64) ((root.reg 2#5 - 1664#64) + 864#64)
      ((root.reg 2#5 - 1664#64) + 1360#64) root)
    (snapshot : SnapshotDisjoint (mulEntryPointers (reboundPointEntry expanded)) 12#5 256) :
    let u := pointMulEntry (reboundPointEntry expanded)
    CallerPointLoopState (root.pc + 2752#64) ((root.reg 2#5 - 1664#64) + 864#64)
      ((root.reg 2#5 - 1664#64) + 1360#64) 0 u ∧
    BorrowedPhase scope.protected root u := by
  let call := reboundPointEntry expanded
  let u := pointMulEntry call
  let frame := root.reg 2#5 - 1664#64
  have view := pointMulEntry_initial call snapshot
  have opened := pointMulEntry_borrowed call (pointMulEntry_fromMemory entry) (rights.preserved start.permissions)
  have whole : BorrowedPhase scope.protected root u := start.trans opened
  have live := memory.follow whole
  have sp : u.reg 2#5 = frame + 864#64 := view.stack.trans dispatch.frame
  have add (p : Addr) : p - 304#64 = p - 1664#64 + 1360#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have scalar : u.reg 9#5 = frame + 1360#64 := view.scalar.trans (dispatch.scalar.trans (add _))
  have pc : u.pc = root.pc + 2752#64 + 172#64 :=
    (pointMulEntry_pc call).trans (congrArg (· + 172#64) dispatch.pc)
  exact ⟨⟨live, pc, sp, scalar, view.index⟩, whole⟩

end Crypto.Ed25519.PublicKey.RISCV64

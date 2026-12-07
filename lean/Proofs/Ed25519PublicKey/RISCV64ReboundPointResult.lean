import Proofs.Ed25519PublicKey.RISCV64ReboundPointBounds
import Proofs.Ed25519PublicKey.RISCV64CallerPointOutput
import Proofs.Ed25519PublicKey.RISCV64ReboundPointLoop
import Proofs.Ed25519PublicKey.RISCV64PointReturnABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute execute_perm execute_grants)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Ed25519.PublicKey (CallerGeometry)

def CallerPointMulRun (scope : Crypto.Baseline.BorrowScope) (s call : CPU) : Prop :=
  ∃ (_ : PointMulPlacement call)
    (_ : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry call) i)),
    SnapshotDisjoint (mulEntryPointers call) 12#5 256 ∧
    PointOutputDisjoint (mulComputed call) ∧
    PointCoreABI call (mulReturned call) ∧
    BorrowedPhase scope.protected s (mulReturned call)

private theorem pointOutputPosition (p : Addr) : p + 1360#64 + 64#64 = p + 1424#64 := by
  rw [BitVec.add_assoc]
  rfl

private theorem pointStackPosition (p : Addr) : p + 864#64 + 384#64 = p + 1248#64 := by
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem reboundPointMulRunOfFrame {s expanded : CPU} {seed : Vector UInt8 32}
    {scope : Crypto.Baseline.BorrowScope}
    (dispatch : ReboundPointView s expanded seed)
    (entry : PointMulEntryMemory (reboundPointEntry expanded))
    (start : BorrowedPhase scope.protected s (reboundPointEntry expanded))
    (rights : ScopedPermissions scope s.mem)
    (frame : PointByteArea s (s.reg 2#5 - 1664#64) 1664)
    (memory : PointRoundMemory (s.pc + 2752#64) ((s.reg 2#5 - 1664#64) + 864#64)
      ((s.reg 2#5 - 1664#64) + 1360#64) s)
    (snapshot : SnapshotDisjoint (mulEntryPointers (reboundPointEntry expanded)) 12#5 256)
    (separated : PointOutputDisjoint (mulComputed (reboundPointEntry expanded)))
    (kept : SavedCallerReturn (reboundPointEntry expanded) (mulCopied (reboundPointEntry expanded))) :
    CallerPointMulRun scope s (reboundPointEntry expanded) := by
  let call := reboundPointEntry expanded
  let done := mulComputed call
  let copied := mulCopied call
  let base := s.pc + 2752#64
  let floor := s.reg 2#5 - 1664#64
  let stack := floor + 864#64
  have inputs := reboundPointLoop_entry dispatch entry start rights memory snapshot
  let rounds := callerPointLoop inputs.1 (rights.preserved inputs.2.permissions) 256 (by decide)
  have invariant (i : Nat) (fit : i < 256) :
      PointMulIterationGeometry (mulLoop (pointMulEntry call) i) :=
    (rounds.rounds i fit).geometry
  have full : BorrowedPhase scope.protected s done := inputs.2.trans rounds.borrowed
  have stackDone : done.reg 2#5 = stack := rounds.state.stack
  have dest := (mulLoop_keeps (pointMulEntry call) 8#5 (.inl rfl) 256 invariant).trans (pointMulEntry_initial call snapshot).destination
  have outputAddr : done.reg 8#5 = floor + 1424#64 := by
    have aligned (p : Addr) : p - 240#64 = p - 1664#64 + 1424#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    exact dest.trans (dispatch.destination.trans (aligned _))
  have origin : done.pc = base + 258#64 := rounds.state.pc.trans (by rw [if_neg (by decide : ¬ 256 < 256)])
  have source : PointByteArea done (done.reg 2#5) 128 := by
    have a := rounds.state.memory.work.slice 0 128 (by decide) (by decide) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at a
    rw [stackDone]
    exact a
  have areas : PointByteArea done floor 1664 := by
    obtain ⟨_, trace⟩ := full
    exact frame.copy trace.permissions trace.keepsRead
  have out : PointByteArea done (done.reg 8#5) 128 := by
    rw [outputAddr]
    exact areas.slice 1424 128 (by decide) (by decide) (by decide)
  let finish := pointOutput_fromMemory rounds.state.memory.text origin rounds.state.memory.aligned source out separated
  have copiedPath := borrowedSegmentFromPermissions finish (by decide +kernel) (by decide +kernel) output_decode
    (rights.preserved full.permissions)
  have through : BorrowedPhase scope.protected s copied := full.trans copiedPath
  have savedText : CallerText pointMulInstructions base 386 copied := by
    obtain ⟨_, trace⟩ := copiedPath
    exact rounds.state.memory.text.native trace
  have outputView := pointOutput_effect done separated 16 (by decide)
  have copyStack : copied.reg 2#5 = stack := (outputView.reg 2#5 (by decide)).trans stackDone
  have readyPC : copied.pc = base + 354#64 := by
    have next : copied.pc = done.pc + 96#64 := outputView.pc
    rw [next, origin, BitVec.add_assoc]
    rfl
  have saved : PointByteArea copied (copied.reg 2#5 + 384#64) 104 := by
    rw [copyStack, pointStackPosition floor]
    have area := areas.slice 1248 104 (by decide) (by decide) (by decide)
    exact area.copy (execute_perm (pointOutputCode 16) done)
      (fun p width => (execute_grants (pointOutputCode 16) done p width).2)
  let restore := pointMulReturn_fromMemory savedText readyPC rounds.state.memory.aligned saved
  have back := borrowedSegmentFromPermissions restore (by decide +kernel) (by decide +kernel) return_decode
    (rights.preserved through.permissions)
  have abi := pointMulReturned_abi call snapshot invariant separated kept
  let pack : PointMulPlacement call := ⟨pointMulEntry_fromMemory entry,
    fun i h => (rounds.rounds i h).placement, finish, restore⟩
  exact ⟨pack, invariant, snapshot, separated, abi, through.trans back⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reboundPointMul_run {s expanded : CPU} {seed : Vector UInt8 32}
    {scope : Crypto.Baseline.BorrowScope}
    (dispatch : ReboundPointView s expanded seed)
    (entry : PointMulEntryMemory (reboundPointEntry expanded))
    (start : BorrowedPhase scope.protected s (reboundPointEntry expanded))
    (rights : ScopedPermissions scope s.mem)
    (frame : PointByteArea s (s.reg 2#5 - 1664#64) 1664)
    (memory : PointRoundMemory (s.pc + 2752#64) ((s.reg 2#5 - 1664#64) + 864#64)
      ((s.reg 2#5 - 1664#64) + 1360#64) s)
    (snapshot : SnapshotDisjoint (mulEntryPointers (reboundPointEntry expanded)) 12#5 256)
    (even : s.pc.toNat % 2 = 0) :
    CallerPointMulRun scope s (reboundPointEntry expanded) := by
  let call := reboundPointEntry expanded
  let inputs := reboundPointLoop_entry dispatch entry start rights memory snapshot
  let rounds := callerPointLoop inputs.1 (rights.preserved inputs.2.permissions) 256 (by decide)
  have invariant (i : Nat) (fit : i < 256) :
      PointMulIterationGeometry (mulLoop (pointMulEntry call) i) :=
    (rounds.rounds i fit).geometry
  have entered := pointMulEntry_initial call snapshot
  have position : s.reg 2#5 - 240#64 =
      (s.reg 2#5 - 1664#64 + 864#64) + 560#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stack : (pointMulEntry call).reg 2#5 = s.reg 2#5 - 1664#64 + 864#64 :=
    entered.stack.trans dispatch.frame
  have destination : call.reg 10#5 = (pointMulEntry call).reg 2#5 + 560#64 :=
    dispatch.destination.trans (position.trans ((congrArg (· + 560#64) stack).symm))
  have link : (call.reg 1#5).toNat % 2 = 0 := by
    rw [show call.reg 1#5 = _ from dispatch.link]
    exact forwardEven _ _ even (by decide)
  exact reboundPointMulRunOfFrame dispatch entry start rights frame memory snapshot
    (reboundMulOutputDisjoint call snapshot destination invariant)
    (reboundMulSavedReturn call snapshot destination invariant link)

end Crypto.Ed25519.PublicKey.RISCV64

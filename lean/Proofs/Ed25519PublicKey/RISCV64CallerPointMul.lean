import Proofs.Ed25519PublicKey.RISCV64CallerPointOutput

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
theorem publicKeyPointMul_fromCaller {s : CPU} {seed : Vector UInt8 32}
    (root : CallerSHAInitialization s) (dispatch : CallerPointDispatch s seed)
    (entry : PointMulEntryMemory (publicKeyMultiplyEntry s))
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (read : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (point : CallerText pointMulInstructions (s.pc + 2736#64) 386 s) (images : CallerPointImages s) :
    CallerPointMulRun (publicKeyScope s) s (publicKeyMultiplyEntry s) := by
  let call := publicKeyMultiplyEntry s
  let done := mulComputed call
  let copied := mulCopied call
  let base := s.pc + 2736#64
  let floor := s.reg 2#5 - 1664#64
  let stack := floor + 864#64
  have inputs := publicKeyPointLoop_entry root dispatch entry expanded geometry rights read point images
  let rounds := callerPointLoop inputs.1 (rights.preserved inputs.2.permissions) 256 (by decide)
  have invariant (i : Nat) (fit : i < 256) : PointMulIterationGeometry (mulRound s i) :=
    (rounds.rounds i fit).geometry
  have full : BorrowedPhase (publicKeyScope s).protected s done := inputs.2.trans rounds.borrowed
  have snapshot := publicKey_snapshotPlacement s expanded geometry
  have separated := publicKey_mulOutputDisjoint s snapshot invariant
  have stackDone : done.reg 2#5 = stack := rounds.state.stack
  have dest := (mulLoop_keeps (mulStart s) 8#5 (.inl rfl) 256 invariant).trans (pointMulEntry_initial call snapshot).destination
  have outputAddr : done.reg 8#5 = floor + 1424#64 := by
    have arg : call.reg 10#5 = (publicKeyExpanded s).reg 2#5 + 64#64 := (publicKeyMultiply_callArgs s).1
    have sp := (publicKeyMultiply_entryStack s).symm.trans dispatch.stack
    exact dest.trans (arg.trans ((congrArg (· + 64#64) sp).trans (pointOutputPosition floor)))
  have origin : done.pc = base + 258#64 := rounds.state.pc.trans (by rw [if_neg (by decide : ¬ 256 < 256)])
  have source : PointByteArea done (done.reg 2#5) 128 := by
    have a := rounds.state.memory.work.slice 0 128 (by decide) (by decide) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at a
    rw [stackDone]
    exact a
  have frame := rootStackArea root.expand.entry read
  have areas : PointByteArea done floor 1664 := by
    obtain ⟨_, trace⟩ := full
    exact frame.copy trace.permissions trace.keepsRead
  have out : PointByteArea done (done.reg 8#5) 128 := by
    rw [outputAddr]
    exact areas.slice 1424 128 (by decide) (by decide) (by decide)
  let finish := pointOutput_fromMemory rounds.state.memory.text origin rounds.state.memory.aligned source out separated
  have copiedPath := borrowedSegmentFromPermissions finish (by decide +kernel) (by decide +kernel) output_decode
    (rights.preserved full.permissions)
  have through : BorrowedPhase (publicKeyScope s).protected s copied := full.trans copiedPath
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
  have link : (call.reg 1#5).toNat % 2 = 0 := by
    rw [show call.reg 1#5 = _ from publicKey_multiplyLink s expanded.returns]
    exact forwardEven s.pc 54 root.expand.entry.pcEven (by decide)
  have kept := publicKey_mulSavedReturn s snapshot invariant link
  have abi := pointMulReturned_abi call snapshot invariant separated kept
  let pack : PointMulPlacement call := ⟨pointMulEntry_fromMemory entry,
    fun i h => (rounds.rounds i h).placement, finish, restore⟩
  exact ⟨pack, invariant, snapshot, separated, abi, through.trans back⟩

end Crypto.Ed25519.PublicKey.RISCV64

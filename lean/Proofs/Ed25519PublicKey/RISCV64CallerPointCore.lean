import Proofs.Ed25519PublicKey.RISCV64CallerPointCoreCapture

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)

private def returnOffset (f : PointOperation) := byteLength (f.code.take (f.code.length - 15))

private theorem pointCoreLast (f : PointOperation) : 0 < f.callCount := by cases f <;> decide

private theorem finalFieldReturn (f : PointOperation) :
    (f.callAt (f.callCount - 1)).callOffset + 4 = returnOffset f ∧ returnOffset f % 2 = 0 := by
  cases f <;> decide +kernel

private theorem bodyReturnPC (f : PointOperation) (s : CPU) (input : PointCoreInput f s) :
    (pointWorked f s).pc = s.pc + BitVec.ofNat 64 (returnOffset f) := by
  let schedule := pointCallSchedule f s.pc (pointOperands f s) input.aligned input.startPC
  let last : Fin f.callCount := ⟨f.callCount - 1, by have := pointCoreLast f; omega⟩
  have bound : last.val + 1 = f.callCount := by change f.callCount - 1 + 1 = _; have := pointCoreLast f; omega
  have step := (schedule.steps last).pc
  change (fieldCallsRun f (pointOperands f s) (last.val + 1)).pc =
    s.pc + BitVec.ofNat 64 (f.callAt last.val).callOffset + 4#64 at step
  rw [bound, BitVec.add_assoc, ← show BitVec.ofNat 64 4 = 4#64 from rfl, ← BitVec.ofNat_add,
    show (f.callAt last.val).callOffset + 4 = _ from (finalFieldReturn f).1] at step
  exact step

set_option maxRecDepth 8192 in
private noncomputable def pointCoreRet_fromBody {f : PointOperation} {s : CPU} (entry : PointCoreMemory f s)
    (input : PointCoreInput f s) {scope : Crypto.Baseline.BorrowScope}
    (front : BorrowedPhase scope.protected s (pointWorked f s)) :
    SegmentAccess f.returnImage f.returnCode (pointWorked f s) (pointReturned f s) := by
  let work := pointWorked f s
  let schedule := pointCallSchedule f s.pc (pointOperands f s) input.aligned input.startPC
  have sp : work.reg 2#5 = reservedStack s f.locals :=
    (schedule.keeps f.callCount (Nat.le_refl _) 2#5 (.inl rfl)).trans (pointOperand_stacks f s input).2.2
  have pc := bodyReturnPC f s input
  have even : work.pc.toNat % 2 = 0 := by
    rw [show work.pc = _ from pc]
    exact forwardEven _ _ entry.even (finalFieldReturn f).2
  obtain ⟨_, traced⟩ := front
  have text := entry.text.core.native traced
  have aligned : (64 + f.locals) % 8 = 0 := by cases f <;> decide
  have frame : PointByteArea work (work.reg 2#5 + BitVec.ofNat 64 f.locals) 104 := by
    rw [sp]
    have area := entry.frame.slice (64 + f.locals) 104 (by omega) aligned (by decide)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at area
    exact area.copy traced.permissions traced.keepsRead
  exact pointCoreReturn_fromMemory text pc even frame

set_option maxRecDepth 8192 in
noncomputable def pointCore_fromMemory {f : PointOperation} {s : CPU} (entry : PointCoreMemory f s)
    (input : PointCoreInput f s) {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    PointCorePlacement f s := by
  let capture := pointCoreCapture_fromMemory entry input rights
  have bodyMemory := pointBodyMemory_fromCapture entry input capture
  have bodyRights := rights.preserved capture.trace.permissions
  let body := pointFields_fromMemory bodyMemory input.startPC bodyRights
  have path := fieldCalls_borrowed f (pointOperands f s) body bodyRights
  have ran := capture.trace.trans path
  exact ⟨capture.prefixRun.save, capture.prefixRun.target, capture.first, capture.second, body,
    pointCoreRet_fromBody entry input ran⟩

theorem pointCore_sailFromMemory {f : PointOperation} {s : CPU} (entry : PointCoreMemory f s)
    (input : PointCoreInput f s) {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    NativePhase s (pointReturned f s) :=
  pointCore_sail f s input (pointCore_fromMemory entry input rights)

end Crypto.Ed25519.PublicKey.RISCV64

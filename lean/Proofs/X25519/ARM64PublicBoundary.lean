import Proofs.X25519.ARM64PublicFinish
import Proofs.X25519.ARM64Scheduled
import Proofs.AES128CTR.ARM64TraceFrames

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay callerLeave checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters ctr_frame_enter_events ctr_frame_leave_events)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)

private theorem Caller.save_events {base : BitVec 64} (c : Caller base) :
    decodedEvents saveFrame c.cpu = Crypto.AES128CTR.ARM64.ctrFrameEnterEvents c.cpu.pc c.cpu.sp 512 := by
  have aligned : c.cpu.spAligned = true := by
    rw [Arm64.State.spAligned, beq_iff_eq]
    exact Crypto.HMACSHA256.ARM64.stack_mask _ c.stackAlignment
  have frameAligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
    Crypto.HMACSHA256.ARM64.stack_mask _
      (Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAlignment (by decide)
        (by have := c.allocated; omega))
  apply ctr_frame_enter_events _ _ aligned frameAligned
  intro i
  have onStack := c.stack_write (736 + 8 * i.val) 8 (by have := i.isLt; omega)
  have address := saved_base c.cpu
  change (stackAllocation c.cpu).base + BitVec.ofNat 64 736 = c.cpu.sp - 96#64 at address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, address] at onStack
  exact onStack

private theorem Caller.return_events {base : BitVec 64} (c : Caller base) {s : Arm64.State}
    (run : BodyRun base c.body s c.scalar c.coordinate) :
    decodedEvents (callerLeave 512) s =
      Crypto.AES128CTR.ARM64.ctrFrameLeaveEvents s.pc s.sp (c.cpu.readReg64 .lr) 512 :=
  ctr_frame_leave_events _ _ _ (c.restore_alignment run) (c.restore_reads run)
    (c.saved_word run (⟨1, by decide⟩ : Fin 12))

private theorem paired_entry {base : BitVec 64} (a b : Caller base)
    (same : PublicRegisters [0, 1, 2] a.cpu b.cpu) : PairedReplay base a.cpu b.cpu a.body b.body := by
  obtain ⟨_, saveA⟩ := a.replay.before
  obtain ⟨_, saveB⟩ := b.replay.before
  obtain ⟨_, scalarA⟩ := a.replay.scalar
  obtain ⟨_, scalarB⟩ := b.replay.scalar
  obtain ⟨_, coordinateA⟩ := a.replay.coordinate
  obtain ⟨_, coordinateB⟩ := b.replay.coordinate
  obtain ⟨_, pointsA⟩ := a.replay.points
  obtain ⟨_, pointsB⟩ := b.replay.points
  have enterEvents : decodedEvents saveFrame a.cpu = decodedEvents saveFrame b.cpu := by
    rw [a.save_events, b.save_events, same.pc, same.stack]
  have trace := saveA.decoded_events.trans (enterEvents.trans saveB.decoded_events.symm)
  have permitted := checkStraightLine_permitted entry_bytes.1
  have saved : PairedReplay base a.cpu b.cpu (prologue a.cpu) (prologue b.cpu) :=
    ⟨_, LinkedReplay.ofLocal saveA .ladder permitted,
      trace ▸ LinkedReplay.ofLocal saveB .ladder permitted⟩
  have startA := a.start
  have startB := b.start
  have savedPublic : PublicRegisters [0, 1, 2] (prologue a.cpu) (prologue b.cpu) := by
    refine ⟨startA.pc.trans ((congrArg (· + 32) same.pc).trans startB.pc.symm),
      startA.stack.trans ((congrArg (· - 608) same.stack).trans startB.stack.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact startA.scalar.trans ((same.values 0 (by simp)).trans startB.scalar.symm)
    · exact startA.coordinate.trans ((same.values 1 (by simp)).trans startB.coordinate.symm)
    · exact startA.destination.trans ((same.values 2 (by simp)).trans startB.destination.symm)
  obtain ⟨scalar, afterScalar⟩ := PairedReplay.ofLocal scalarA scalarB .ladder
    (checkStraightLine_permitted entry_bytes.2.1) savedPublic (by decide +kernel) (by decide +kernel)
  obtain ⟨coordinate, afterCoordinate⟩ := PairedReplay.ofLocal coordinateA coordinateB .ladder
    (checkStraightLine_permitted entry_bytes.2.2.1) afterScalar (by decide +kernel) (by decide +kernel)
  obtain ⟨points, _⟩ := PairedReplay.ofLocal pointsA pointsB .ladder
    (checkStraightLine_permitted entry_bytes.2.2.2) afterCoordinate (by decide +kernel) (by decide +kernel)
  exact saved.append (scalar.append (coordinate.append points))

theorem NativeResult.paired {base : BitVec 64} (a b : Invocation base) {outA outB : Arm64.State}
    (one : NativeResult a.toCaller outA) (two : NativeResult b.toCaller outB) (publicEq : a.publiclyAgrees b) :
    PairedReplay base a.cpu b.cpu outA outB := by
  have publicFields := publicEq.1
  have stack := congrArg PublicBoundary.stackPointer publicFields
  have link := congrArg PublicBoundary.returnAddress publicFields
  have result := congrArg PublicBoundary.resultAddress publicFields
  have publicArgs : PublicRegisters [0, 1, 2] a.cpu b.cpu := by
    refine ⟨a.pc.trans b.pc.symm, stack, ?_⟩
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact congrArg PublicBoundary.scalarAddress publicFields
    · exact congrArg PublicBoundary.coordinateAddress publicFields
    · exact result
  have entered := paired_entry a.toCaller b.toCaller publicArgs
  have readyA := a.toCaller.body_ready
  have readyB := b.toCaller.body_ready
  have bodySP := a.toCaller.body_layout.1.trans ((congrArg (· - 608#64) stack).trans b.toCaller.body_layout.1.symm)
  have loopPublic : PublicRegisters [21] a.toCaller.body b.toCaller.body := by
    refine ⟨readyA.entry.pc.trans readyB.entry.pc.symm, bodySP, ?_⟩
    intro reg present
    obtain rfl := List.mem_singleton.mp present
    exact readyA.entry.counter.trans readyB.entry.counter.symm
  have bodyDestination := a.toCaller.body_layout.2.trans (result.trans b.toCaller.body_layout.2.symm)
  obtain ⟨returnedA, _, beforeA, _, _, endA⟩ := one.path
  obtain ⟨returnedB, _, beforeB, _, _, endB⟩ := two.path
  have middle := beforeA.paired beforeB readyA readyB loopPublic bodyDestination publicEq.2
  have epilogueSP := beforeA.stack.trans (bodySP.trans beforeB.stack.symm)
  have returnAddress : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr := link
  have endEvents : decodedEvents (callerLeave 512) returnedA = decodedEvents (callerLeave 512) returnedB := by
    rw [a.toCaller.return_events beforeA, b.toCaller.return_events beforeB, beforeA.pc, beforeB.pc,
      epilogueSP, returnAddress]
  have events := endA.decoded_events.trans (endEvents.trans endB.decoded_events.symm)
  have keep := checkStraightLine_permitted epilogue_replay_bytes
  have returned : PairedReplay base _ _ outA outB :=
    ⟨_, LinkedReplay.ofLocal endA .ladder keep, events ▸ LinkedReplay.ofLocal endB .ladder keep⟩
  exact entered.append (middle.append returned)

end Crypto.X25519.Ladder.ARM64

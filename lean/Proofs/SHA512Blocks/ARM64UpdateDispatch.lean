import Proofs.SHA512Blocks.ARM64CallerHandoff
import Proofs.SHA512OneShot.ARM64UpdateControl

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512OneShot.ARM64 (fullCall)

def fullArgs := fullCall.take 3 ++ [storeCount, pointCount]
def fullBranch := Arm64.Instr.bl 368#64
def fullSite (s : Arm64.State) := runDecoded fullArgs s
def fullEntry (s : Arm64.State) := runDecoded [fullBranch] (fullSite s)

theorem fullArgs_checked : checkStraightLine update 156 fullArgs = true := by decide +kernel

private theorem args_effect (s : Arm64.State) :
    let ready := runDecoded (fullCall.take 3) s
    ready.pc = s.pc + 12#64 ∧ ready.mem = s.mem ∧ ready.status = s.status ∧
      ready.sp = s.sp ∧ ready.readReg64 .x0 = s.readReg64 .x19 ∧
      ready.readReg64 .x1 = s.readReg64 .x20 ∧ ready.readReg64 .x2 = s.readReg64 .x2 ∧
      ready.readReg64 .x20 = s.readReg64 .x20 + (s.readReg64 .x2 <<< 7) := by
  simp (config := {decide := true}) [fullCall, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical,
    Arm64.evalAddSub, Arm64.checkRegSPAligned, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

structure FullEntryView (base : Word) (s out : Arm64.State) : Prop where
  target : out.pc = base + 544#64
  link : out.readReg64 .lr = base + 180#64
  stack : out.sp = s.sp
  context : out.readReg64 .x0 = s.readReg64 .x19
  data : out.readReg64 .x1 = s.readReg64 .x20
  pointer : out.readReg64 .x2 = s.sp + 96#64
  count : countValue out = s.readReg64 .x2
  status : out.status = s.status
  memory : out.mem = s.mem.write64 (s.sp + 96#64) (s.readReg64 .x2)

set_option maxRecDepth 8192 in
theorem direct_effect {base : Word} (s : Arm64.State) (pc : s.pc = base + 156#64)
    (aligned : s.spAligned = true) (writable : s.mem.canWrite (s.sp + 96#64) 8 = true) :
    FullEntryView base s (fullEntry s) := by
  let ready := runDecoded (fullCall.take 3) s
  obtain ⟨p, m, alive, stack, ctx, src, count, _⟩ := args_effect s
  have readyAligned : ready.spAligned = true := by
    change (ready.sp &&& 15#64 == 0#64) = true
    rw [stack]
    exact aligned
  have next := store_count ready readyAligned (by rw [stack, m]; exact writable)
  let call := fullSite s
  have view := branch_effect call 368#64
  have callShape : call = runDecoded [storeCount, pointCount] ready := rfl
  have callPC : call.pc = base + 176#64 := by
    rw [callShape, next.pc, p, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have ptr : (fullEntry s).readReg64 .x2 = s.sp + 96#64 :=
    view.countPointer.trans (next.pointer.trans (congrArg (· + 96#64) stack))
  have mem : (fullEntry s).mem = s.mem.write64 (s.sp + 96#64) (s.readReg64 .x2) := by
    rw [show (fullEntry s).mem = _ from view.memory, callShape, next.frame, m, stack, count]
  refine ⟨?_, ?_, view.frame.trans (next.stack.trans stack), view.hash.trans (next.state.trans ctx),
    view.data.trans (next.data.trans src), ptr, ?_, view.status.trans (next.status.trans alive), mem⟩
  · rw [show (fullEntry s).pc = _ from view.target, callPC, BitVec.add_assoc]
    rfl
  · rw [show (fullEntry s).readReg64 .lr = _ from view.link, callPC, BitVec.add_assoc]
    rfl
  · change (fullEntry s).mem.read64 ((fullEntry s).readReg64 .x2) = _
    rw [show (fullEntry s).mem = _ from view.memory, show (fullEntry s).readReg64 .x2 = _ from view.countPointer,
      callShape, next.pointer]
    exact next.loaded.trans count

set_option maxRecDepth 8192 in
theorem direct_replays {base : Word} (s : Arm64.State) (pc : s.pc = base + 156#64)
    (alive : s.status = .Running) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + 96#64) 8 = true) (text : (update base).CodeLoaded s.mem) :
    ∃ events, Replay (update base) s fullArgs events (fullSite s) ∧
      Replay (update base) (fullSite s) [fullBranch] [instructionObservation fullBranch (fullSite s)] (fullEntry s) := by
  have branch := branch_effect (fullSite s) 368#64
  have direct := direct_effect s pc aligned writable
  have ready : (fullSite s).status = .Running := branch.status.symm.trans (direct.status.trans alive)
  have sitePC : (fullSite s).pc = base + 176#64 := by
    have advanced : (fullSite s).pc + 4#64 = base + 180#64 := branch.link.symm.trans direct.link
    bv_omega
  obtain ⟨trace, front⟩ := fragment_replay fullArgs_checked pc text ready
  have jump := checked_branch (off := 176) (by decide) sitePC update_calls.2.1
    (front.keeps_code (checkStraightLine_permitted fullArgs_checked) text) ready
  exact ⟨trace, front, jump⟩

end Crypto.SHA512Blocks.ARM64.Caller

import Proofs.BlsPsi2.ARMThroughY

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read)
open Crypto.Poly1305.ARM64 (callerLeave run_append leave_caller release_locals releaseLocals addImm
  checkStraightLine checkStraightLine_permitted fragment_replay routineImage)
open Crypto.HMACSHA256.ARM64 (restoreState restored_register read64_eq_of_cells savedRegister
  writeWords_word frameMem decodedEvents decodedEvents_append restore_code_events frameReturnEvents)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

def leaveCode : List Instr := clearStatus :: callerLeave 192

theorem leave_decoded : checkStraightLine (routineImage arm64Instructions) 352 leaveCode = true := by
  decide +kernel

def statusWritten (s : State) : State := runDecoded [clearStatus] s
def released (s : State) : State := releaseLocals (statusWritten s) 192
def completed (s : State) : State := runDecoded leaveCode s

private theorem status_written (s : State) :
    statusWritten s = (s.writeReg64 .x0 0#64).advancePC := by
  simp [statusWritten,clearStatus,runDecoded,execInstWithSvc,
    execMoveWide,State.readReg,State.writeReg,State.writeReg64,State.advancePC,RegFile.write]

def exitEvents (pc sp lr : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp+192#64,[]⟩] ++
    frameReturnEvents (pc+8#64) (sp+192#64) 96#64 lr

structure Finished {base : Address} (c : Invocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = 0#64
  pc : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  point : readState out.mem (pointAddr c.cpu) = reference (originalPoint c.cpu)
  outside : ∀ p, ¬(frame c.cpu).Contains p → ¬(pointArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem finish {base : Address} (c : Invocation base) {s : State} {past}
    (path : LinkedExecution (imageAt base) c.cpu past s) (tail : ThroughZ c s) :
    LinkedExecution (imageAt base) s (exitEvents s.pc s.sp (c.cpu.readReg64 .lr)) (completed s) ∧
      Finished c (completed s) := by
  have stack : (released s).sp = c.cpu.sp-96#64 := by
    unfold released
    rw [status_written]
    change s.sp+192#64 = c.cpu.sp-96#64
    rw [tail.stack]
    bv_omega
  have live : (statusWritten s).status = .Running := by rw [status_written]; exact tail.live
  have mem : (released s).mem = s.mem := by
    unfold released
    rw [status_written]
    rfl
  have aligned : (released s).spAligned = true := by
    rw [State.spAligned,stack,Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)]
    decide
  have canRead (i : Fin 12) : (released s).mem.canRead ((released s).sp+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [mem,stack,← saved_base]
    exact caller_region_read _ _ (saved_valid c)
      (fun p h => keeps_read path p 1 (c.readStack p (saved_inside c h))) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have original (i : Fin 12) : (released s).mem.read64 ((released s).sp+BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    rw [mem,stack]
    have shared : s.mem.read64 (c.cpu.sp-96#64+BitVec.ofNat 64 (8 * i.val)) =
        (frameMem c.cpu 96#64).read64 (c.cpu.sp-96#64+BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [← saved_base,BitVec.add_assoc,← BitVec.ofNat_add]
      rw [← (head_effect c).memory]
      exact tail.savedFrame _ (caller_region_contains_offset _ (saved_valid c) (8 * i.val + j.val)
        (by change _ < 96; have := i.isLt; have := j.isLt; omega))
    rw [shared,frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have release_run : runDecoded [addImm .sp .sp 192] (statusWritten s) = released s :=
    release_locals _ _
  have returned : completed s = restoreState (released s) 96#64 := by
    change runDecoded ([clearStatus] ++ callerLeave 192) s = _
    rw [run_append]
    exact leave_caller (statusWritten s) 192 aligned canRead
  have event1 : instructionObservation clearStatus s = ⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩ := by
    change (⟨s.pc,(statusWritten s).pc,s.sp,(statusWritten s).sp,[]⟩ : InstructionObservation) = _
    rw [status_written]; rfl
  have event2 : instructionObservation (addImm .sp .sp 192) (statusWritten s) =
      ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp+192#64,[]⟩ := by
    unfold instructionObservation
    rw [show execInstWithSvc noSyscalls (addImm .sp .sp 192) (statusWritten s) = released s from
      release_locals _ _]
    unfold released
    rw [status_written]
    simp [releaseLocals,State.writeReg64,State.advancePC,RegFile.write,BitVec.add_assoc,dataAccesses,addImm]
  have observations : decodedEvents leaveCode s = exitEvents s.pc s.sp (c.cpu.readReg64 .lr) := by
    change decodedEvents ([clearStatus] ++ ([addImm .sp .sp 192] ++ Crypto.HMACSHA256.ARM64.restoreCode 96#64)) s = _
    rw [decodedEvents_append,decodedEvents_append]
    change [instructionObservation clearStatus s] ++
      ([instructionObservation (addImm .sp .sp 192) (statusWritten s)] ++
        decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) (runDecoded [addImm .sp .sp 192] (statusWritten s))) = _
    rw [event1,event2,release_run,restore_code_events _ _ aligned canRead,
      show (released s).mem.read64 ((released s).sp+8#64) = c.cpu.readReg64 .lr from original ⟨1,by decide⟩]
    have endPC : (released s).pc = s.pc+8#64 := by
      unfold released
      rw [status_written]
      change s.pc+4#64+4#64 = _
      rw [BitVec.add_assoc]
      rfl
    have endSP : (released s).sp = s.sp+192#64 := by
      unfold released
      rw [status_written]
      rfl
    rw [endPC,endSP]
    rfl
  have restored : ∀ i : Fin 12, (completed s).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) := by
    intro i
    rw [returned]
    exact (restored_register _ _ i).trans (original i)
  have running : (completed s).status = .Running := by rw [returned]; exact live
  have ram : (completed s).mem = s.mem := by rw [returned]; exact mem
  have plat : PlatformFrame c.cpu (completed s) := tail.platform.trans
    (decoded_register_frame keepX18 leaveCode s (by decide +kernel))
  have abi : ModeledCPUABI c.cpu (completed s) := by
    refine ⟨?_,?_,plat.vectors,plat.fpsr,plat.threadPointer⟩
    · funext j
      fin_cases j
      · exact platform_x18 plat
      all_goals first
        | exact restored ⟨2,by decide⟩ | exact restored ⟨3,by decide⟩
        | exact restored ⟨4,by decide⟩ | exact restored ⟨5,by decide⟩
        | exact restored ⟨6,by decide⟩ | exact restored ⟨7,by decide⟩
        | exact restored ⟨8,by decide⟩ | exact restored ⟨9,by decide⟩
        | exact restored ⟨10,by decide⟩ | exact restored ⟨11,by decide⟩
        | exact restored ⟨0,by decide⟩ | exact restored ⟨1,by decide⟩
    · rw [returned]
      change (released s).sp+96#64 = _
      rw [stack,BitVec.sub_add_cancel]
  obtain ⟨events,proof⟩ := fragment_replay leave_decoded tail.pc (path.keeps_code (c.loaded .wrapper)) running
  have thenRun := @replay_linked Image (imageAt base) Image.wrapper s (completed s) leaveCode events proof
    (checkStraightLine_permitted leave_decoded)
  rw [proof.decoded_events,observations] at thenRun
  refine ⟨thenRun,⟨?_,?_,running,abi,?_,?_⟩⟩
  · rw [returned,released,status_written]; rfl
  · rw [returned]; exact original ⟨1,by decide⟩
  · rw [ram]; exact tail.point
  · intro p stack point; rw [ram]; exact tail.frame p stack point

def instructionBound : Nat := zBound + 9

theorem complete_paired {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ Finished c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ Finished d right := by
  obtain ⟨s,t,body,elapsed,lhs,fst,rhs,snd⟩ := through_z c d same
  obtain ⟨l,lf⟩ := finish c lhs fst
  obtain ⟨r,rf⟩ := finish d rhs snd
  have pc : s.pc = t.pc := fst.pc.trans snd.pc.symm
  have sp : s.sp = t.sp := by rw [fst.stack,snd.stack,same.sp]
  rw [← pc,← sp,← same.continuation] at r
  have tailLen : (exitEvents s.pc s.sp (c.cpu.readReg64 .lr)).length = 9 := rfl
  have limit : (body ++ exitEvents s.pc s.sp (c.cpu.readReg64 .lr)).length ≤ instructionBound := by
    rw [List.length_append,tailLen,instructionBound]
    omega
  exact ⟨_,_,_,limit,lhs.append l,lf,rhs.append r,rf⟩

end Crypto.BlsPsi2.ARM64

import Proofs.BlsPsi.ARMHeadLinked

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read)
open Crypto.Poly1305.ARM64 (callerLeave run_append leave_caller release_locals releaseLocals addImm
  checkStraightLine checkStraightLine_permitted fragment_replay routineImage)
open Crypto.HMACSHA256.ARM64 (restoreState restored_register read64_eq_of_cells savedRegister
  writeWords_word frameMem decodedEvents decodedEvents_append restore_code_events frameReturnEvents)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsPsi2.ARM64 (PlatformFrame platform_x18 keepX18)

def leaveCode : List Instr := (clear .x0) :: callerLeave 288

theorem leave_decoded : checkStraightLine (routineImage arm64Instructions) 376 leaveCode = true := by
  decide +kernel

def statusWritten (s : State) : State := runDecoded [(clear .x0)] s
def released (s : State) : State := releaseLocals (statusWritten s) 288
def completed (s : State) : State := runDecoded leaveCode s

private theorem status_written (s : State) :
    statusWritten s = (s.writeReg64 .x0 0#64).advancePC := by
  simp [statusWritten,clear,runDecoded,execInstWithSvc,
    execMoveWide,State.readReg,State.writeReg,State.writeReg64,State.advancePC,RegFile.write]

def exitEvents (pc sp lr : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp+288#64,[]⟩] ++
    frameReturnEvents (pc+8#64) (sp+288#64) 96#64 lr

structure ReadyToLeave {base : Address} (c : Invocation base) (s : State) : Prop where
  pc : s.pc = base+376#64
  stack : s.sp = c.cpu.sp-384#64
  live : s.status = .Running
  platform : PlatformFrame c.cpu s
  savedFrame : ∀ p, (saved c.cpu).Contains p → s.mem.cells p = (captured c.cpu).mem.cells p

structure Finished {base : Address} (c : Invocation base) (before out : State) : Prop where
  status : out.readReg64 .x0 = 0#64
  pc : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  memory : out.mem = before.mem

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem finish {base : Address} (c : Invocation base) {s : State} {past}
    (path : LinkedExecution (imageAt base) c.cpu past s) (tail : ReadyToLeave c s) :
    LinkedExecution (imageAt base) s (exitEvents s.pc s.sp (c.cpu.readReg64 .lr)) (completed s) ∧
      Finished c s (completed s) := by
  have stack : (released s).sp = c.cpu.sp-96#64 := by
    unfold released
    rw [status_written]
    change s.sp+288#64 = c.cpu.sp-96#64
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
      rw [← (capture_invocation c).memory]
      exact tail.savedFrame _ (caller_region_contains_offset _ (saved_valid c) (8 * i.val + j.val)
        (by change _ < 96; have := i.isLt; have := j.isLt; omega))
    rw [shared,frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have release_run : runDecoded [addImm .sp .sp 288] (statusWritten s) = released s :=
    release_locals _ _
  have returned : completed s = restoreState (released s) 96#64 := by
    change runDecoded ([(clear .x0)] ++ callerLeave 288) s = _
    rw [run_append]
    exact leave_caller (statusWritten s) 288 aligned canRead
  have event1 : instructionObservation (clear .x0) s = ⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩ := by
    change (⟨s.pc,(statusWritten s).pc,s.sp,(statusWritten s).sp,[]⟩ : InstructionObservation) = _
    rw [status_written]; rfl
  have event2 : instructionObservation (addImm .sp .sp 288) (statusWritten s) =
      ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp+288#64,[]⟩ := by
    unfold instructionObservation
    rw [show execInstWithSvc noSyscalls (addImm .sp .sp 288) (statusWritten s) = released s from
      release_locals _ _]
    unfold released
    rw [status_written]
    simp [releaseLocals,State.writeReg64,State.advancePC,RegFile.write,BitVec.add_assoc,dataAccesses,addImm]
  have observations : decodedEvents leaveCode s = exitEvents s.pc s.sp (c.cpu.readReg64 .lr) := by
    change decodedEvents ([(clear .x0)] ++ ([addImm .sp .sp 288] ++ Crypto.HMACSHA256.ARM64.restoreCode 96#64)) s = _
    rw [decodedEvents_append,decodedEvents_append]
    change [instructionObservation (clear .x0) s] ++
      ([instructionObservation (addImm .sp .sp 288) (statusWritten s)] ++
        decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) (runDecoded [addImm .sp .sp 288] (statusWritten s))) = _
    rw [event1,event2,release_run,restore_code_events _ _ aligned canRead,
      show (released s).mem.read64 ((released s).sp+8#64) = c.cpu.readReg64 .lr from original ⟨1,by decide⟩]
    have endPC : (released s).pc = s.pc+8#64 := by
      unfold released
      rw [status_written]
      change s.pc+4#64+4#64 = _
      rw [BitVec.add_assoc]
      rfl
    have endSP : (released s).sp = s.sp+288#64 := by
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
  refine ⟨thenRun,⟨?_,?_,running,abi,ram⟩⟩
  · rw [returned,released,status_written]; rfl
  · rw [returned]; exact original ⟨1,by decide⟩

end Crypto.BlsPsi.ARM64

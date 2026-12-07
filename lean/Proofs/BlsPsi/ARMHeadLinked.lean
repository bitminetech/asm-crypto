import Proofs.BlsPsi.ARMHead
import Proofs.BlsPsi.ARMInvocation
import Proofs.BlsFpToBytes.ARMEntry

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (enteredState saveCode enter_code save_code_events decodedEvents
  decodedEvents_append frameEnterEvents writeWords_outside)

def captureLocals : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 288 false, move .x20 .x0, move .x19 .x1,
    addImm .x12 .x20 192, clear .x9]

theorem saved_base (s : State) : (saved s).base = s.sp-96#64 := by
  unfold saved frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem saved_valid {base : Address} (c : Invocation base) : (saved c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1840+96 ≤ 1936; decide)

theorem saved_inside {base : Address} (c : Invocation base) {p : Address}
    (h : (saved c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1840+96 ≤ 1936; decide) p h

theorem save_permits {base : Address} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp-96#64+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← saved_base]
  exact caller_region_write _ _ (saved_valid c) (fun p h => c.writeStack p (saved_inside c h))
    _ _ (by change _ ≤ 96; have := i.isLt; omega)

theorem saved_aligned {base : Address} (c : Invocation base) :
    (c.cpu.sp-96#64) &&& 15#64 = 0#64 :=
  Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem capture_invocation {base : Address} (c : Invocation base) : Captured c.cpu (captured c.cpu) :=
  capture_effect c.cpu c.alignedSP (saved_aligned c) (save_permits c)

theorem head_outside {base : Address} (c : Invocation base) {p : Address}
    (outside : ¬(saved c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (saved_valid c) p outside
  rw [saved_base] at delta
  rw [(capture_invocation c).memory]
  exact writeWords_outside _ _ _ 12 p delta

def reserveEvents (pc sp : Address) : List InstructionObservation :=
  let after := sp - 288#64
  [⟨pc,pc+4#64,sp,after,[]⟩,⟨pc+4#64,pc+8#64,after,after,[]⟩,
   ⟨pc+8#64,pc+12#64,after,after,[]⟩,⟨pc+12#64,pc+16#64,after,after,[]⟩,⟨pc+16#64,pc+20#64,after,after,[]⟩]

set_option maxRecDepth 18000 in
theorem reserve_events (s : State) :
    decodedEvents captureLocals s = reserveEvents s.pc s.sp := by
  let sub : Instr := Crypto.Poly1305.ARM64.subImm .sp .sp 288
  let rest : List Instr := [move .x20 .x0, move .x19 .x1, addImm .x12 .x20 192, clear .x9]
  let t := Crypto.Poly1305.ARM64.reserveLocals s 288
  have step : Crypto.ChaCha20.ARM64.execute sub s = t :=
    Crypto.Poly1305.ARM64.reserve_locals s 288
  have observation : instructionObservation sub s = ⟨s.pc,s.pc+4#64,s.sp,s.sp-288#64,[]⟩ := by
    change (⟨s.pc,(Crypto.ChaCha20.ARM64.execute sub s).pc,s.sp,
      (Crypto.ChaCha20.ARM64.execute sub s).sp,[]⟩ : InstructionObservation) = _
    rw [step]
    rfl
  have restEvents : decodedEvents rest t =
      [⟨t.pc,t.pc+4#64,t.sp,t.sp,[]⟩,⟨t.pc+4#64,t.pc+8#64,t.sp,t.sp,[]⟩,
       ⟨t.pc+8#64,t.pc+12#64,t.sp,t.sp,[]⟩,⟨t.pc+12#64,t.pc+16#64,t.sp,t.sp,[]⟩] := by
    generalize t = u
    simp (config := {decide := true}) [rest,addImm,clear,decodedEvents,instructionObservation,dataAccesses,move,
      execInstWithSvc,execAddSubImm,execLogicalShift,execMoveWide,evalAddSub,evalLogical,shiftVal,
      shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setPC,State.advancePC,
      RegFile.read,RegFile.write,Reg.x0,Reg.x9,Reg.x12,Reg.x19,BitVec.add_assoc]
  change instructionObservation sub s :: decodedEvents rest (Crypto.ChaCha20.ARM64.execute sub s) = _
  rw [step,observation,restEvents]
  change (_ :: [⟨s.pc+4#64,s.pc+4#64+4#64,s.sp-288#64,s.sp-288#64,[]⟩,
    ⟨s.pc+4#64+4#64,s.pc+4#64+8#64,s.sp-288#64,s.sp-288#64,[]⟩,
    ⟨s.pc+4#64+8#64,s.pc+4#64+12#64,s.sp-288#64,s.sp-288#64,[]⟩,
    ⟨s.pc+4#64+12#64,s.pc+4#64+16#64,s.sp-288#64,s.sp-288#64,[]⟩] : List InstructionObservation) = _
  simp only [BitVec.add_assoc]
  rfl

def headEvents (pc sp : Address) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++ reserveEvents (pc+28#64) (sp-96#64)

set_option maxRecDepth 18000 in
theorem head_linked {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (headEvents c.cpu.pc c.cpu.sp) (captured c.cpu) := by
  have pc : c.cpu.pc = base+BitVec.ofNat 64 0 := by simpa using c.pc
  have live : (captured c.cpu).status = .Running := (capture_invocation c).active.trans c.live
  obtain ⟨events,path⟩ := fragment_replay capture_checked pc (c.loaded .wrapper) live
  have observations : decodedEvents capture c.cpu = headEvents c.cpu.pc c.cpu.sp := by
    rw [show capture = saveCode 96#64 ++ captureLocals from rfl,decodedEvents_append,save_code_events _ _ c.alignedSP (saved_aligned c) (save_permits c),
      enter_code _ _ c.alignedSP (saved_aligned c) (save_permits c),reserve_events]
    rfl
  rw [← observations, ← path.decoded_events]
  exact @replay_linked Image (imageAt base) Image.wrapper c.cpu (captured c.cpu) capture events
    path (checkStraightLine_permitted capture_checked)

end Crypto.BlsPsi.ARM64

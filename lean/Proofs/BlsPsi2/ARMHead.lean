import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMMask
import Proofs.BlsPsi2.ARMAffine
import Proofs.BlsFpToBytes.ARMEntry

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage run_append)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem saveCode enter_code save_code_events decodedEvents
  decodedEvents_append frameEnterEvents writeWords_outside)

def reserveAndCapture : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 192 false, move .x19 .x0,
   .addSubImm .W64 .ADD .x12 .x19 192 false, .moveWide .W64 .MOVZ .x9 0 0]

def headCode : List Instr := saveCode 96#64 ++ reserveAndCapture

theorem head_decoded : checkStraightLine (routineImage arm64Instructions) 0 headCode = true := by
  decide +kernel

def headState (s : State) : State := runDecoded headCode s

structure Head (s : State) : Prop where
  sp : (headState s).sp = s.sp-288#64
  source : (headState s).readReg64 .x12 = s.readReg64 .x0+192#64
  zero : (headState s).readReg64 .x9 = 0
  input : (headState s).readReg64 .x19 = s.readReg64 .x0
  memory : (headState s).mem = frameMem s 96#64
  pc : (headState s).pc = s.pc+44#64
  active : (headState s).status = s.status
  platform : PlatformFrame s (headState s)

theorem saved_base (s : State) : (saved s).base = s.sp-96#64 := by
  unfold saved frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem saved_valid {base : Address} (c : Invocation base) : (saved c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1744+96 ≤ 1840; decide)

theorem saved_inside {base : Address} (c : Invocation base) {p : Address}
    (h : (saved c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1744+96 ≤ 1840; decide) p h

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
theorem head_effect {base : Address} (c : Invocation base) : Head c.cpu := by
  have save := enter_code c.cpu 96#64 c.alignedSP (saved_aligned c) (save_permits c)

  have platform : PlatformFrame c.cpu (headState c.cpu) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame keepX18 headCode c.cpu (by decide +kernel)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,platform⟩
  all_goals
    rw [headState,headCode,run_append,save]
    simp (config := {decide := true}) [reserveAndCapture,enteredState,runDecoded,move,
      execInstWithSvc,execAddSubImm,execLogicalShift,execMoveWide,evalAddSub,evalLogical,
      shiftVal,shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setMem,
      State.setPC,State.advancePC,RegFile.read,RegFile.write,Reg.x0,Reg.x9,Reg.x12,Reg.x19,Reg.x29,
      BitVec.add_assoc,BitVec.sub_eq_add_neg]
  · change (AddWithCarry64 (c.cpu.sp + -96#64) (~~~192#64) true).1 = _
    rw [addWithCarry64_sub]
    bv_omega
  · exact addWithCarry64_add _ _

theorem head_outside {base : Address} (c : Invocation base) {p : Address}
    (outside : ¬(saved c.cpu).Contains p) :
    (headState c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (saved_valid c) p outside
  rw [saved_base] at delta
  rw [(head_effect c).memory]
  exact writeWords_outside _ _ _ 12 p delta

def reserveEvents (pc sp : Address) : List InstructionObservation :=
  let after := sp - 192#64
  [⟨pc,pc+4#64,sp,after,[]⟩,⟨pc+4#64,pc+8#64,after,after,[]⟩,
   ⟨pc+8#64,pc+12#64,after,after,[]⟩,⟨pc+12#64,pc+16#64,after,after,[]⟩]

set_option maxRecDepth 18000 in
theorem reserve_events (s : State) :
    decodedEvents reserveAndCapture s = reserveEvents s.pc s.sp := by
  let sub : Instr := Crypto.Poly1305.ARM64.subImm .sp .sp 192
  let rest : List Instr :=
    [move .x19 .x0, .addSubImm .W64 .ADD .x12 .x19 192 false, .moveWide .W64 .MOVZ .x9 0 0]
  let t := Crypto.Poly1305.ARM64.reserveLocals s 192
  have step : Crypto.ChaCha20.ARM64.execute sub s = t :=
    Crypto.Poly1305.ARM64.reserve_locals s 192
  have observation : instructionObservation sub s = ⟨s.pc,s.pc+4#64,s.sp,s.sp-192#64,[]⟩ := by
    change (⟨s.pc,(Crypto.ChaCha20.ARM64.execute sub s).pc,s.sp,
      (Crypto.ChaCha20.ARM64.execute sub s).sp,[]⟩ : InstructionObservation) = _
    rw [step]
    rfl
  have restEvents : decodedEvents rest t =
      [⟨t.pc,t.pc+4#64,t.sp,t.sp,[]⟩,⟨t.pc+4#64,t.pc+8#64,t.sp,t.sp,[]⟩,
       ⟨t.pc+8#64,t.pc+12#64,t.sp,t.sp,[]⟩] := by
    generalize t = u
    simp (config := {decide := true}) [rest,decodedEvents,instructionObservation,dataAccesses,move,
      execInstWithSvc,execAddSubImm,execLogicalShift,execMoveWide,evalAddSub,evalLogical,shiftVal,
      shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setPC,State.advancePC,
      RegFile.read,RegFile.write,Reg.x0,Reg.x9,Reg.x12,Reg.x19,BitVec.add_assoc]
  change instructionObservation sub s :: decodedEvents rest (Crypto.ChaCha20.ARM64.execute sub s) = _
  rw [step,observation,restEvents]
  change (_ :: [⟨s.pc+4#64,s.pc+4#64+4#64,s.sp-192#64,s.sp-192#64,[]⟩,
    ⟨s.pc+4#64+4#64,s.pc+4#64+8#64,s.sp-192#64,s.sp-192#64,[]⟩,
    ⟨s.pc+4#64+8#64,s.pc+4#64+12#64,s.sp-192#64,s.sp-192#64,[]⟩] : List InstructionObservation) = _
  simp only [BitVec.add_assoc]
  rfl

def headEvents (pc sp : Address) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++ reserveEvents (pc+28#64) (sp-96#64)

set_option maxRecDepth 18000 in
theorem head_linked {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (headEvents c.cpu.pc c.cpu.sp) (headState c.cpu) := by
  have pc : c.cpu.pc = base+BitVec.ofNat 64 0 := by simpa using c.pc
  have live : (headState c.cpu).status = .Running := (head_effect c).active.trans c.live
  obtain ⟨events,path⟩ := fragment_replay head_decoded pc (c.loaded .wrapper) live
  have observations : decodedEvents headCode c.cpu = headEvents c.cpu.pc c.cpu.sp := by
    rw [headCode,decodedEvents_append,save_code_events _ _ c.alignedSP (saved_aligned c) (save_permits c),
      enter_code _ _ c.alignedSP (saved_aligned c) (save_permits c),reserve_events]
    rfl
  rw [← observations, ← path.decoded_events]
  exact @replay_linked Image (imageAt base) Image.wrapper c.cpu (headState c.cpu) headCode events
    path (checkStraightLine_permitted head_decoded)

end Crypto.BlsPsi2.ARM64

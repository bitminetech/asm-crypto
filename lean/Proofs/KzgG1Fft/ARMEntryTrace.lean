import Proofs.KzgG1Fft.ARMReserve

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure Public (c d : Context) : Prop where
  req : c.req = d.req
  stack : c.frame = d.frame
  base : c.base = d.base
variable {c d : Context}
open Arm64
open Crypto.HMACSHA256.ARM64 (enter_code save_code_events)
open Crypto.Poly1305.ARM64 (subImm reserve_locals)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length enteredState)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals)
open Crypto.X25519.Mul.ARM64 (mov)


theorem args_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (size : s.readReg64 .x1 = t.readReg64 .x1)
    (a : s.mem.canRead (s.readReg64 .x1) 8 = true) (b : t.mem.canRead (t.readReg64 .x1) 8 = true)
    :
    decodedEvents pointers s = decodedEvents pointers t := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at size a b
  simp (config := {decide := true}) [pointers,setupOps,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,execLdr,Memory.readSized,MemWidth.bytes,checkAddrSPAligned,
    AddrMode.baseReg,checkRegSPAligned,evalAddrMode,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.setMem,State.setPC,State.advancePC,RegFile.read,RegFile.write,a,b,pc,sp,execAddSubImm,evalAddSub]
  all_goals simp [size]

theorem entry_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    entryEvents c = entryEvents d ∧ (entryEvents c).length ≤ 24 := by
  have pc : c.entry.pc = d.entry.pc := same.base
  have sp : c.entry.sp = d.entry.sp := congrArg Stack.top same.stack
  unfold entryEvents
  constructor
  · have enter : decodedEvents (callerEnter 320) c.entry = decodedEvents (callerEnter 320) d.entry := by
      rw [callerEnter,decodedEvents_append,decodedEvents_append,
        save_code_events _ _ h.stackAligned h.frameAligned h.saveWrite,
        save_code_events _ _ g.stackAligned g.frameAligned g.saveWrite,
        enter_code _ _ h.stackAligned h.frameAligned h.saveWrite,
        enter_code _ _ g.stackAligned g.frameAligned g.saveWrite]
      simp (config := {decide := true}) [subImm,decodedEvents,instructionObservation,dataAccesses,enteredState,pc,sp,
        execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,
        State.writeReg64,State.advancePC,State.setPC]
    rw [capture_bytes,decodedEvents_append,decodedEvents_append,enter,
      enter_caller _ _ h.stackAligned h.frameAligned h.saveWrite,
      enter_caller _ _ g.stackAligned g.frameAligned g.saveWrite]
    apply congrArg (decodedEvents (callerEnter 320) d.entry ++ ·)
    apply args_public
    · simp [reserveLocals,enteredState,pc]
    · simp [reserveLocals,enteredState,sp]
    · exact congrArg Request.count same.req
    · exact h.countRead
    · exact g.countRead
  · rw [decodedEvents_length];decide +kernel


#print axioms entry_public

end Crypto.Kzg.G1Fft.ARM64

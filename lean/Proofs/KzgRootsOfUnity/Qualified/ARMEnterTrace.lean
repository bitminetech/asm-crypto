import Proofs.KzgRootsOfUnity.Qualified.ARMInvocation
import Proofs.Poly1305.ARM64MacTraceModel

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.HMACSHA256.ARM64 (saveCode enteredState enter_code decodedEvents decodedEvents_append save_code_events)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted Replay.decoded_events)

private def entryTail : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 80 false,
   Crypto.X25519.Mul.ARM64.mov .x19 .x1, .ldr .W64 .X64 false .x20 (.Offset .x0 0)]

private theorem entry_tail_events {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) (arg : s.readReg64 .x0 = t.readReg64 .x0)
    (ra : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (rb : t.mem.canRead (t.readReg64 .x0) 8 = true) :
    decodedEvents entryTail s = decodedEvents entryTail t := by
  simp only [entryTail, decodedEvents, instructionObservation, dataAccesses]
  congr 2 <;> first | exact pc | exact sp |
    simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift,
      Arm64.evalAddSub, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
      Crypto.X25519.Mul.ARM64.mov, Arm64.execLdr, Arm64.evalAddrMode, Arm64.AddrMode.baseReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x19, Arm64.Reg.x0, pc, sp] at *
  all_goals simp [← arg, ra, show t.mem.canRead (s.regs.regs 0#5) 8 = true from arg.symm ▸ rb, Arm64.State.setStatus, State.advancePC]

theorem entry_events {s t : State} (a : SaveGrants s) (b : SaveGrants t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (arg : s.readReg64 .x0 = t.readReg64 .x0)
    (ra : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (rb : t.mem.canRead (t.readReg64 .x0) 8 = true) :
    decodedEvents enterCode s = decodedEvents enterCode t := by
  change decodedEvents (saveCode 96#64 ++ entryTail) s = decodedEvents (saveCode 96#64 ++ entryTail) t
  rw [decodedEvents_append, decodedEvents_append,
    save_code_events _ _ a.aligned a.saveAligned a.writes, save_code_events _ _ b.aligned b.saveAligned b.writes,
    enter_code _ _ a.aligned a.saveAligned a.writes, enter_code _ _ b.aligned b.saveAligned b.writes, pc, sp]
  apply congrArg (_ ++ ·)
  apply entry_tail_events
  · change s.pc + 28#64 = t.pc + 28#64
    rw [pc]
  · change s.sp - 96#64 = t.sp - 96#64
    rw [sp]
  · simpa (config := { decide := true }) [enteredState, State.readReg64, State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x29] using arg
  · have reads : (Crypto.HMACSHA256.ARM64.frameMem s 96).canRead (s.readReg64 .x0) 8 = true := Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ ra
    simpa (config := { decide := true }) [enteredState, State.readReg64, State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x29] using reads
  · have reads : (Crypto.HMACSHA256.ARM64.frameMem t 96).canRead (t.readReg64 .x0) 8 = true := Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ rb
    simpa (config := { decide := true }) [enteredState, State.readReg64, State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x29] using reads

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64

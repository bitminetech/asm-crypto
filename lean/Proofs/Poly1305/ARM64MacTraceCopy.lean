import Proofs.Poly1305.ARM64MacCopy
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem mac_copy_iteration_events (s : Arm64.State)
    (read : s.mem.canRead (macTailSource s + s.readReg64 .x11) 1 = true)
    (store : s.mem.canWrite (s.readReg64 .x13 + s.readReg64 .x11) 1 = true) :
    decodedEvents macTailCopy s =
      [nextEvent s.pc s.sp [⟨false, macTailSource s + s.readReg64 .x11, 1⟩],
       nextEvent (s.pc + 4#64) s.sp [⟨true, s.readReg64 .x13 + s.readReg64 .x11, 1⟩],
       nextEvent (s.pc + 8#64) s.sp, nextEvent (s.pc + 12#64) s.sp,
       ⟨s.pc + 16#64, (runDecoded macTailCopy s).pc, s.sp, s.sp, []⟩] := by
  unfold macTailSource at read
  have add := addWithCarry64_add (s.readReg64 .x11) 1#64
  simp (config := {decide := true}) [macTailCopy, macTailSource, addImm, nextEvent,
    instructionObservation, dataAccesses, decodedEvents, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.extendVal, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, read, store, add,
    BitVec.add_assoc, BitVec.truncate_eq_setWidth]
  all_goals split <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem mac_copy_events (s : Arm64.State) (n : Nat) (grants : MacCopyGrants s) (fits : n ≤ macTailCount s) :
    decodedEvents (macCopyPath n) s =
      tailCopyEvents s.pc s.sp (macTailSource s) (s.readReg64 .x13) (macTailCount s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := runDecoded (macCopyPath n) s
    have facts := mac_copy s n grants (by omega)
    have active : n < macTailCount s := by omega
    have read : mid.mem.canRead (macTailSource mid + mid.readReg64 .x11) 1 = true := by
      rw [facts.source, facts.index]
      exact facts.canRead _ _ (grants.input _ active)
    have store : mid.mem.canWrite (mid.readReg64 .x13 + mid.readReg64 .x11) 1 = true := by
      rw [facts.target, facts.index, facts.canWrite]
      exact grants.output _ (active.trans grants.short)
    have next := (mac_copy s (n + 1) grants fits).pc
    rw [macCopyPath, run_append] at next
    have pc : mid.pc = s.pc := by rw [facts.pc, if_pos active]
    rw [macCopyPath, decodedEvents_append, ih (by omega)]
    simp only [tailCopyEvents, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [mac_copy_iteration_events mid read store, pc, facts.source, facts.index, facts.stack,
      facts.target, next]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9800000 in
theorem mac_tail_setup_events (s : Arm64.State) (aligned : s.spAligned = true)
    (low : s.mem.canWrite (macTailStart s) 8 = true)
    (high : s.mem.canWrite (macTailStart s + 8#64) 8 = true) :
    decodedEvents macTailSetup s = tailSetupEvents s.pc s.sp := by
  change s.mem.canWrite (s.sp + 64#64) 8 = true at low
  have hi : s.mem.canWrite (s.sp + 72#64) 8 = true := by simpa [macTailStart, BitVec.add_assoc] using high
  simp (config := {decide := true}) [macTailSetup, tailSetupEvents, emptyEvents, nextEvent, decodedEvents,
    instructionObservation, dataAccesses, macMaskFull, macAdd, addImm, setReg, Arm64.execInstWithSvc, Arm64.execStp,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x13, Arm64.Reg.x20, Arm64.Reg.x21,
    Arm64.Reg.x22, addWithCarry64_add, aligned, low, hi, BitVec.add_assoc, List.range_succ, BitVec.ofNat_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem mac_tail_marker_events (s : Arm64.State)
    (store : s.mem.canWrite (s.readReg64 .x13 + s.readReg64 .x9) 1 = true)
    (low : s.mem.canWrite (macControl s.sp) 8 = true)
    (high : s.mem.canWrite (macControl s.sp + 8#64) 8 = true) :
    decodedEvents macTailArgs s = tailMarkerEvents s.pc s.sp (s.readReg64 .x13) (macTailCount s) := by
  simp only [macControl, BitVec.add_assoc, show (80#64 + 8#64 : Word) = 88#64 by decide] at low high
  simp (config := {decide := true}) [macTailArgs, macControlArgs, tailMarkerEvents, emptyEvents, nextEvent, decodedEvents,
    instructionObservation, dataAccesses, macTailCount, macMove, addImm, setReg, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.execStr, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.extendVal, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x9, Arm64.Reg.x12, Arm64.Reg.x13,
    Arm64.Reg.x21, low, high, store, addWithCarry64_add, BitVec.add_assoc, BitVec.truncate_eq_setWidth, List.range_succ,
    BitVec.ofNat_add]

end Crypto.Poly1305.ARM64

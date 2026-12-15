import Proofs.Secp256k1PointAdd.ARMInvoke
import Proofs.P256ModPow.ARMPublicFlow
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Secp256k1.PointAdd.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events enter_code enteredState frameEnterEvents)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters paired_flow checkedFlow operations)
open Crypto.Poly1305.ARM64 (callerEnter subImm emptyEvents nextEvent reserveLocals enter_caller)

set_option maxRecDepth 19000
set_option maxHeartbeats 9000000

structure SameEntry (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  input : s.readReg64 .x0 = t.readReg64 .x0
  second : s.readReg64 .x1 = t.readReg64 .x1
  output : s.readReg64 .x2 = t.readReg64 .x2
  ret : s.readReg64 .lr = t.readReg64 .lr

private theorem setup_events (s : State) :
    decodedEvents setup s = emptyEvents s.pc s.sp 3 := by
  simp (config := {decide := true}) [setup, move, emptyEvents, nextEvent,
    decodedEvents, instructionObservation, Crypto.ARM64.Imported.dataAccesses,
    Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setPC,
    BitVec.add_assoc, List.range_succ, BitVec.ofNat_add]

private theorem opening_events {base : BitVec 64} (s : State) (c : Invocation base s) :
    decodedEvents (callerEnter 448 ++ setup) s =
      (frameEnterEvents s.pc s.sp 96#64 ++
        [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 544#64, []⟩]) ++
        emptyEvents (s.pc + 32#64) (s.sp - 544#64) 3 := by
  have sp : (reserveLocals (enteredState s 96#64) 448).sp = s.sp - 544#64 := by
    change s.sp - 96#64 - 448#64 = _
    bv_omega
  have pc : (reserveLocals (enteredState s 96#64) 448).pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  rw [decodedEvents_append, enter_caller s 448 c.aligned c.saveAligned (writable_save c), setup_events, sp, pc]
  congr 1
  rw [callerEnter, decodedEvents_append, save_code_events _ _ c.aligned c.saveAligned (writable_save c),
    enter_code _ _ c.aligned c.saveAligned (writable_save c)]
  have allocate := Crypto.Poly1305.ARM64.reserve_locals (enteredState s 96#64) 448
  change frameEnterEvents s.pc s.sp 96#64 ++
    [instructionObservation (subImm .sp .sp 448) (enteredState s 96#64)] = _
  unfold instructionObservation
  change frameEnterEvents s.pc s.sp 96#64 ++
    [⟨(enteredState s 96#64).pc, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 448) (enteredState s 96#64)).pc,
      (enteredState s 96#64).sp, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 448) (enteredState s 96#64)).sp, []⟩] = _
  rw [allocate, pc, sp]
  rfl

theorem opening_trace_public {base : BitVec 64} {s t : State} (same : SameEntry s t)
    (cS : Invocation base s) (cT : Invocation base t) :
    decodedEvents (callerEnter 448 ++ setup) s = decodedEvents (callerEnter 448 ++ setup) t := by
  rw [opening_events _ cS, opening_events _ cT, same.pc, same.stack]

private def copyFlow (kept : List (BitVec 5)) (code : List Arm64.Instr) : PublicFlow :=
  [(code[0]!, 13#5 :: kept), (code[1]!, 14#5 :: 13#5 :: kept)] ++
    fixedRegisters (14#5 :: 13#5 :: kept) (code.drop 2)

private def inputRegs : List (BitVec 5) := [0, 1]
private def outputRegs : List (BitVec 5) := [19]

private def inputFlow : PublicFlow :=
  copyFlow inputRegs (copyCoordinateIn 0) ++ copyFlow inputRegs (copyCoordinateIn 1) ++
    copyFlow inputRegs (copyCoordinateIn 2) ++ copyFlow inputRegs (copyCoordinateIn 3) ++
    copyFlow inputRegs (copyCoordinateIn 4) ++ copyFlow inputRegs (copyCoordinateIn 5)

private def outputFlow : PublicFlow :=
  copyFlow outputRegs (copyCoordinateOut 0) ++ copyFlow outputRegs (copyCoordinateOut 1) ++
    copyFlow outputRegs (copyCoordinateOut 2)

private theorem input_flow_checked :
    operations inputFlow = copyInput ∧ checkedFlow inputRegs inputFlow = true ∧
      needsFlags (operations inputFlow) = false := by decide +kernel

private theorem output_flow_checked :
    operations outputFlow = copyResult ∧ checkedFlow outputRegs outputFlow = true ∧
      needsFlags (operations outputFlow) = false := by decide +kernel

theorem input_trace_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (input : s.readReg64 .x0 = t.readReg64 .x0) (second : s.readReg64 .x1 = t.readReg64 .x1)
    (liveS : (runDecoded copyInput s).status = .Running) (liveT : (runDecoded copyInput t).status = .Running) :
    decodedEvents copyInput s = decodedEvents copyInput t := by
  have registers : PublicRegisters inputRegs s t := by
    refine ⟨pc, stack, ?_⟩
    intro r member
    simp only [inputRegs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact input
    · exact second
  have ⟨ops, check, flagFree⟩ := input_flow_checked
  have trace := (paired_flow inputFlow registers (fun impossible => by rw [flagFree] at impossible; contradiction)
    check (ops.symm ▸ liveS) (ops.symm ▸ liveT)).1
  rwa [ops] at trace

theorem output_trace_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (output : s.readReg64 .x19 = t.readReg64 .x19)
    (liveS : (runDecoded copyResult s).status = .Running) (liveT : (runDecoded copyResult t).status = .Running) :
    decodedEvents copyResult s = decodedEvents copyResult t := by
  have registers : PublicRegisters outputRegs s t := by
    refine ⟨pc, stack, ?_⟩
    intro r member
    have eq : r = 19#5 := List.mem_singleton.mp member
    subst r
    exact output
  have ⟨ops, check, flagFree⟩ := output_flow_checked
  have trace := (paired_flow outputFlow registers (fun impossible => by rw [flagFree] at impossible; contradiction)
    check (ops.symm ▸ liveS) (ops.symm ▸ liveT)).1
  rwa [ops] at trace

end Crypto.Secp256k1.PointAdd.ARM64

import Proofs.Secp256k1PointMul.ARMResult
import Proofs.P256ModPow.ARMPublicFlow
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events enter_code enteredState frameEnterEvents)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters paired_flow checkedFlow operations)
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Crypto.Poly1305.ARM64 (callerEnter subImm emptyEvents nextEvent reserveLocals enter_caller)

set_option maxRecDepth 19000
set_option maxHeartbeats 9000000

structure SameEntry (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  scalar : s.readReg64 .x1 = t.readReg64 .x1
  point : s.readReg64 .x0 = t.readReg64 .x0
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
    decodedEvents (callerEnter 288 ++ setup) s =
      (frameEnterEvents s.pc s.sp 96#64 ++
        [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 384#64, []⟩]) ++
        emptyEvents (s.pc + 32#64) (s.sp - 384#64) 3 := by
  have frameAligned := aligned_saves c.aligned
  have sp : (reserveLocals (enteredState s 96#64) 288).sp = s.sp - 384#64 := by
    change s.sp - 96#64 - 288#64 = _
    bv_omega
  have pc : (reserveLocals (enteredState s 96#64) 288).pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  rw [decodedEvents_append, enter_caller s 288 c.aligned frameAligned c.writes_saved, setup_events, sp, pc]
  congr 1
  rw [callerEnter, decodedEvents_append, save_code_events _ _ c.aligned frameAligned c.writes_saved,
    enter_code _ _ c.aligned frameAligned c.writes_saved]
  have allocate := Crypto.Poly1305.ARM64.reserve_locals (enteredState s 96#64) 288
  change frameEnterEvents s.pc s.sp 96#64 ++
    [instructionObservation (subImm .sp .sp 288) (enteredState s 96#64)] = _
  unfold instructionObservation
  change frameEnterEvents s.pc s.sp 96#64 ++
    [⟨(enteredState s 96#64).pc, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 288) (enteredState s 96#64)).pc,
      (enteredState s 96#64).sp, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 288) (enteredState s 96#64)).sp, []⟩] = _
  rw [allocate, pc, sp]
  rfl

theorem opening_trace_public {base : BitVec 64} {s t : State} (same : SameEntry s t)
    (cS : Invocation base s) (cT : Invocation base t) :
    decodedEvents (callerEnter 288 ++ setup) s = decodedEvents (callerEnter 288 ++ setup) t := by
  rw [opening_events _ cS, opening_events _ cT, same.pc, same.stack]

private def copyFlow (kept : List (BitVec 5)) (code : List Arm64.Instr) : PublicFlow :=
  [(code[0]!, 13#5 :: kept), (code[1]!, 14#5 :: 13#5 :: kept)] ++
    fixedRegisters (14#5 :: 13#5 :: kept) (code.drop 2)

private def baseFlow : PublicFlow :=
  copyFlow [0] (copyCoordinateIn 0) ++ copyFlow [0] (copyCoordinateIn 1) ++ copyFlow [0] (copyCoordinateIn 2)

private def outputFlow : PublicFlow :=
  copyFlow [19] (copyCoordinateOut 0) ++ copyFlow [19] (copyCoordinateOut 1) ++
    copyFlow [19] (copyCoordinateOut 2)

private def initializeFlow : PublicFlow :=
  fixedRegisters [28] (zeroCode 0) ++ copyFlow [28] (copyAt .montgomeryOne 32 40) ++
    fixedRegisters [28] (zeroCode 64 ++ setIndex)

private theorem base_flow_checked :
    operations baseFlow = copyBase ∧ checkedFlow [0] baseFlow = true ∧
      needsFlags (operations baseFlow) = false := by decide +kernel

private theorem output_flow_checked :
    operations outputFlow = copyResult ∧ checkedFlow [19] outputFlow = true ∧
      needsFlags (operations outputFlow) = false := by decide +kernel

private theorem seed_flow_checked :
    operations initializeFlow = seed ∧ checkedFlow [28] initializeFlow = true ∧
      needsFlags (operations initializeFlow) = false := by decide +kernel

private theorem paired_fixed {s t : State} {code : List Arm64.Instr} {r : BitVec 5}
    (flow : PublicFlow)
    (checked : operations flow = code ∧ checkedFlow [r] flow = true ∧ needsFlags (operations flow) = false)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (ptr : s.readReg64 (.gpr r) = t.readReg64 (.gpr r))
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running) :
    decodedEvents code s = decodedEvents code t := by
  have registers : PublicRegisters [r] s t := by
    refine ⟨pc, stack, ?_⟩
    intro reg h
    obtain rfl := List.mem_singleton.mp h
    exact ptr
  obtain ⟨ops, check, flagFree⟩ := checked
  have trace := (paired_flow flow registers (fun h => by rw [flagFree] at h; contradiction)
    check (ops.symm ▸ liveS) (ops.symm ▸ liveT)).1
  rwa [ops] at trace

theorem Invocation.entry_pair {base : BitVec 64} {s t : State} (cS : Invocation base s) (cT : Invocation base t)
    (pub : SameEntry s t) (sDone : (enteredLoop s).status = .Running)
    (tDone : (enteredLoop t).status = .Running) : entryEvents s = entryEvents t := by
  obtain ⟨sPath, sOpen⟩ := cS.opening
  obtain ⟨tPath, tOpen⟩ := cT.opening
  have sCopy := read_input _ (cS.input_frame sOpen sPath)
  have tCopy := read_input _ (cT.input_frame tOpen tPath)
  have openPC := sOpen.pc.trans tOpen.pc.symm
  have openSP := sOpen.stack.trans ((congrArg (fun v => v - 384#64) pub.stack).trans tOpen.stack.symm)
  have openInput := sOpen.input.trans (pub.point.trans tOpen.input.symm)
  have copies := paired_fixed baseFlow base_flow_checked openPC openSP openInput
    (sCopy.status.trans sOpen.live) (tCopy.status.trans tOpen.live)
  have copiedPC := sCopy.pc.trans ((congrArg (fun v => v + 72#64) openPC).trans tCopy.pc.symm)
  have copiedSP := sCopy.stack.trans (openSP.trans tCopy.stack.symm)
  have copiedPool := sCopy.modulus.trans (sOpen.table.trans (tCopy.modulus.trans tOpen.table).symm)
  have seedTrace := paired_fixed initializeFlow seed_flow_checked copiedPC copiedSP copiedPool sDone tDone
  unfold entryEvents copiedState
  rw [opening_trace_public pub cS cT, copies, seedTrace]

theorem output_pair {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ptr : s.readReg64 .x19 = t.readReg64 .x19)
    (liveS : (runDecoded copyResult s).status = .Running) (liveT : (runDecoded copyResult t).status = .Running) :
    decodedEvents copyResult s = decodedEvents copyResult t :=
  paired_fixed outputFlow output_flow_checked pc sp ptr liveS liveT

end Crypto.Secp256k1.PointMul.ARM64

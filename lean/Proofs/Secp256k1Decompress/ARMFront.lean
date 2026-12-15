import Proofs.P256ModPow.ARMPublicFlow
import Proofs.Secp256k1Decompress.ARMChildren

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters paired_flow checkedFlow operations)
open Crypto.P256.PointLoad.ARM64 (compareModulus)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append frameEnterEvents saveCode save_code_events enter_code
  enteredState)
open Crypto.Poly1305.ARM64 (callerEnter subImm reserveLocals reserve_locals)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)


open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)
open Crypto.Secp256k1.PublicKey.ARM64 (emitCoordinate)

theorem flow_trace (flow : PublicFlow) {known : List (BitVec 5)} {s t : State} {code : List Instr}
    (checked : operations flow = code ∧ checkedFlow known flow = true ∧ needsFlags (operations flow) = false)
    (same : PublicRegisters known s t) (ls : (runDecoded code s).status = .Running)
    (lt : (runDecoded code t).status = .Running) : decodedEvents code s = decodedEvents code t := by
  obtain ⟨ops, check, noFlags⟩ := checked
  have trace := (paired_flow flow same (fun h => by rw [noFlags] at h; contradiction) check
    (ops.symm ▸ ls) (ops.symm ▸ lt)).1
  rwa [ops] at trace

private theorem frame_event {base : BitVec 64} {s : State} (c : Invocation base s) :
    decodedEvents (callerEnter 160) s = frameEnterEvents s.pc s.sp 96#64 ++
      [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 256#64, []⟩] := by
  have aligned : s.spAligned = true := beq_iff_eq.mpr (mask_aligned s.sp c.stackAlignment)
  have grant : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [← saved_base]
    exact Crypto.ARM64.Imported.caller_region_write _ _ c.saved_valid
      (fun p h => c.stackWrite.write p (c.saved_inside p h))
      _ _ (by change _ ≤ 96; have := i.isLt; omega)
  rw [callerEnter, decodedEvents_append, save_code_events _ _ aligned (aligned_saves aligned) grant,
    enter_code _ _ aligned (aligned_saves aligned) grant]
  change frameEnterEvents s.pc s.sp 96#64 ++ [instructionObservation (subImm .sp .sp 160) (enteredState s 96#64)] = _
  unfold instructionObservation
  change frameEnterEvents s.pc s.sp 96#64 ++
    [⟨(enteredState s 96#64).pc, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 160) (enteredState s 96#64)).pc,
     (enteredState s 96#64).sp, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 160) (enteredState s 96#64)).sp, []⟩] = _
  rw [reserve_locals]
  have p : (reserveLocals (enteredState s 96#64) 160).pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    bv_omega
  have sp : (reserveLocals (enteredState s 96#64) 160).sp = s.sp - 256#64 := by
    change s.sp - 96#64 - 160#64 = _
    bv_omega
  rw [p, sp]
  rfl


theorem child_public (k : Child) {u v : State} (pc : u.pc = v.pc) (sp : u.sp = v.sp) :
    k.events u = k.events v := by
  cases k <;> simp (config := {decide := true}) [Child.events,Child.arguments,Child.jump,decodedEvents,
    instructionObservation,Crypto.ARM64.Imported.dataAccesses,runDecoded,Crypto.ChaCha20.ARM64.execute,
    execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64,State.advancePC,State.setPC,pc,sp]

theorem lift_public {base : BitVec 64} {s t : State}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t) : liftEvents s = liftEvents t := by

  have x := left.saved
  have y := right.saved
  have pub : PublicRegisters [] (opened s) (opened t) :=
    ⟨by rw [x.pc,y.pc,left.start,right.start], by rw [x.stack,y.stack,same.local_eq],by simp⟩
  have flow := flow_trace (fixedRegisters [] setup) (code := setup) (by decide +kernel) pub
    (setup_effect _ |>.live.trans x.live) (setup_effect _ |>.live.trans y.live)
  have edge := child_public .lift (left.lift_position.trans right.lift_position.symm)
    (left.dispatched.stack.trans (pub.stack.trans right.dispatched.stack.symm))
  unfold liftEvents startTrace prologue
  rw [decodedEvents_append,decodedEvents_append,edge]
  unfold opened at flow
  rw [flow,enter,frame_event left,frame_event right,left.start,right.start,same.stack]

theorem gate_public {base : BitVec 64} {s t u v : State} (same : SamePublic s t)
    (x : AfterLift base s u) (y : AfterLift base t v) : gateTrace u = gateTrace v := by

  have stack := x.stack.trans (same.local_eq.trans y.stack.symm)
  have step (w : State) : execInstWithSvc noSyscalls peerGate w = w.setPC (w.pc + if w.readReg64 .x0 = 0#64 then 4#64 else 96#64) := peer_step w
  simp only [gateTrace,gateCode,decodedEvents,instructionObservation,step,State.setPC,x.pc,y.pc,
    AfterLift.status_eq same x y,stack]
  rfl

theorem edge_public {base : BitVec 64} {s t u v : State} {q : PointMul.Point} (same : SamePublic s t)
    (x : Tested base s u) (y : Tested base t v)
    (ok : LiftX.lift (inputBytes s) = some q) (yes : LiftX.lift (inputBytes t) = some q) :
    affineEvents u = affineEvents v := by

  have stack := x.stack.trans (same.local_eq.trans y.stack.symm)
  have pc := (x.accept ok).1.trans (y.accept yes).1.symm
  exact child_public .affine pc stack

end Crypto.Secp256k1.Decompress.ARM64

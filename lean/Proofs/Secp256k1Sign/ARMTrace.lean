import Proofs.Secp256k1Sign.ARMNonce
import Proofs.P256ModPow.ARMPublicFlow

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation InstructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow operations checkedFlow)
open Crypto.P256.PointLoad.ARM64 (limbs compareModulus compare_effect)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.BlsSecretKey.ARM64 (Reads)
open Crypto.Secp256k1.PublicKey (valid orderWords)
open ECDH.ARM64 (run_append)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

structure Ready (s : State) : Prop where
  live : s.status = .Running
  readable : Reads s.mem (loadAt s)
  table : readLimbs s.mem (loadAt s) = orderWords

private theorem loaded {s : State} (h : Ready s) : (runDecoded loadOrder s).status = .Running := by
  have alive := (check_effect s h.readable h.table).live.trans h.live
  rw [check, run_append, run_append] at alive
  have stable (t : State) : (runDecoded combine t).status = t.status := by
    simp [combine, runDecoded, execInstWithSvc, execLogicalShift, evalLogical, State.writeReg,
      State.writeReg64, State.setPC, State.advancePC]
  rwa [stable, (compare_effect _).status] at alive

private theorem compare_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (compareModulus ++ combine) s = decodedEvents (compareModulus ++ combine) t := by
  simp (config := {decide := true}) [compareModulus, combine, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execAddSubShift, execAddSubCarry, evalAddSub, shiftVal,
    shift64, State.readReg, State.writeReg, State.writeReg64, Reg.xzr, State.setPState,
    State.advancePC, BitVec.add_assoc, pc, sp, execLogicalShift, evalLogical]

theorem check_public {s t : State} (same : PublicRegisters [26] s t) (a : Ready s) (b : Ready t) :
    decodedEvents check s = decodedEvents check t := by
  let plan := fixedRegisters [26] loadOrder
  have shape : operations plan = loadOrder := by rfl
  have ok : checkedFlow [26] plan = true := by decide +kernel
  have noFlags : needsFlags (operations plan) = false := by rfl
  have both := paired_flow plan same (by simp [noFlags]) ok (shape.symm ▸ loaded a) (shape.symm ▸ loaded b)
  rw [shape] at both
  rw [check, List.append_assoc, decodedEvents_append _ _ s, decodedEvents_append _ _ t, both.1,
    compare_public both.2.pc both.2.stack]

private theorem mask_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents mask s = decodedEvents mask t := by
  simp (config := {decide := true}) [mask, decodedEvents, instructionObservation, dataAccesses,
    execInstWithSvc, execCondSelect, State.writeReg, State.writeReg64, State.advancePC, pc, sp]

private theorem mark_event (s : State) : instructionObservation mark s =
    ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
  change (⟨s.pc, (runDecoded [mark] s).pc, s.sp, (runDecoded [mark] s).sp, []⟩ : InstructionObservation) = _
  rw [(mark_effect s).pc, (mark_effect s).stack]

private theorem mark_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents ([mark] ++ mask) s = decodedEvents ([mark] ++ mask) t := by
  have next : (runDecoded [mark] s).pc = (runDecoded [mark] t).pc := by
    rw [(mark_effect s).pc, (mark_effect t).pc, pc]
  have stack : (runDecoded [mark] s).sp = (runDecoded [mark] t).sp := by
    rw [(mark_effect s).stack, (mark_effect t).stack, sp]
  rw [decodedEvents_append, decodedEvents_append, mask_public next stack]
  simp only [decodedEvents, mark_event, pc, sp]

attribute [local irreducible] runDecoded decodedEvents

theorem nonce_public {s t : State} (same : PublicRegisters [26] s t) (a : Ready s) (b : Ready t) :
    decodedEvents nonce s = decodedEvents nonce t := by
  have x := check_effect s a.readable a.table
  have y := check_effect t b.readable b.table
  rw [nonce, List.append_assoc, decodedEvents_append _ _ s, decodedEvents_append _ _ t, check_public same a b,
    mark_public (x.pc.trans ((congrArg (· + 36#64) same.pc).trans y.pc.symm))
      (x.stack.trans (same.stack.trans y.stack.symm))]

attribute [local semireducible] runDecoded decodedEvents

private theorem tail_events (s : State) :
    decodedEvents [selectGate, rejectStatus, rejectGate] s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 8#64, (runDecoded [selectGate, rejectStatus, rejectGate] s).pc, s.sp, s.sp, []⟩] := by
  let a := runDecoded [selectGate] s
  let b := runDecoded [rejectStatus] a
  have apc : a.pc = s.pc + 4#64 := by unfold a; rw [gate_selected]; rfl
  have asp : a.sp = s.sp := by unfold a; rw [gate_selected]; rfl
  have bpc : b.pc = s.pc + 8#64 := by
    change a.pc + 4#64 = _
    rw [apc, BitVec.add_assoc]; rfl
  have bsp : b.sp = s.sp := asp
  have final : (runDecoded [rejectGate] b).sp = s.sp := by rw [gate_branched]; exact bsp
  change ([⟨s.pc, a.pc, s.sp, a.sp, []⟩, ⟨a.pc, b.pc, a.sp, b.sp, []⟩,
    ⟨b.pc, (runDecoded [rejectGate] b).pc, b.sp, (runDecoded [rejectGate] b).sp, []⟩] : List InstructionObservation) =
    [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
     ⟨s.pc + 8#64, (runDecoded [rejectGate] b).pc, s.sp, s.sp, []⟩]
  rw [apc, asp, bpc, bsp, final]

theorem gate_public {s t : State} (same : PublicRegisters [26] s t) (a : Ready s) (b : Ready t)
    (decision : valid (limbs s).value = valid (limbs t).value) :
    decodedEvents gate s = decodedEvents gate t := by
  have eq : (runDecoded gate s).pc = (runDecoded gate t).pc := by
    rw [(test_scalar s a.readable a.table).pc, (test_scalar t b.readable b.table).pc, same.pc, decision]
  have x := check_effect s a.readable a.table
  have y := check_effect t b.readable b.table
  rw [gate, run_append, run_append] at eq
  rw [gate, decodedEvents_append, decodedEvents_append, check_public same a b, tail_events, tail_events,
    eq, x.pc, y.pc, x.stack, y.stack, same.pc, same.stack]

theorem decoded_operand (os : SignImage.ARM64.System) (s : State) (h : Ready s) :
    (limbs (runDecoded (span os 201 15) s)).value = (operand (limbs s).value).val := by
  rw [nonce_bytes, (nonce_effect s h.readable h.table).words, safeWords_value]

end Crypto.Secp256k1.Sign.ARM64

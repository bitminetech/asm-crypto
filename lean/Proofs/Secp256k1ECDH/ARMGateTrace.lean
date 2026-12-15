import Proofs.Secp256k1ECDH.ARMTraceFlows

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

def comparedGate (s : State) : State := runDecoded compareModulus (runDecoded prepareGate s)

def selectedGate (s : State) : State := runDecoded [selectGate] (comparedGate s)

private theorem compare_events {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents compareModulus s = decodedEvents compareModulus t := by
  simp (config := {decide := true}) [compareModulus, decodedEvents, instructionObservation, dataAccesses,
    execInstWithSvc, execAddSubShift, execAddSubCarry, evalAddSub, shiftVal, shift64, State.readReg, State.writeReg,
    State.writeReg64, Reg.xzr, State.setPState, State.advancePC, BitVec.add_assoc, pc, sp]

private theorem select_event (s : State) : instructionObservation selectGate s =
    ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
  change (⟨s.pc, (runDecoded [selectGate] s).pc, s.sp, (runDecoded [selectGate] s).sp, []⟩ :
    InstructionObservation) = _
  rw [gate_selected]
  rfl

private theorem branch_event (s : State) : instructionObservation rejectGate (selectedGate s) =
    ⟨(selectedGate s).pc, (runDecoded gate s).pc, (selectedGate s).sp, (runDecoded gate s).sp, []⟩ := by
  have effect : runDecoded gate s = runDecoded [rejectGate] (selectedGate s) := by
    change runDecoded ((prepareGate ++ compareModulus) ++ ([selectGate] ++ [rejectGate])) s = _
    simp only [selectedGate, comparedGate, run_append]
  rw [effect]
  rfl

private theorem gate_tail (s : State) :
    decodedEvents [selectGate, rejectGate] (runDecoded (prepareGate ++ compareModulus) s) =
      [instructionObservation selectGate (comparedGate s), instructionObservation rejectGate (selectedGate s)] := by
  rw [run_append]
  rfl

attribute [local irreducible] runDecoded decodedEvents

theorem gate_pair {base : BitVec 64} {s t : State} [Prefix s] [Prefix t] (cs : Entry base s) (ct : Entry base t)
    (sp : s.sp = t.sp) (acceptance : valid (inputValue s) = valid (inputValue t)) :
    decodedEvents gate (entered s) = decodedEvents gate (entered t) := by
  have es := enter_native cs
  have et := enter_native ct
  have ps := gate_prepared (entered s) (gate_order_grants cs)
  have pt := gate_prepared (entered t) (gate_order_grants ct)
  have entryPC := es.pc.trans et.pc.symm
  have entrySP := es.stack.trans ((congrArg (· - 384#64) sp).trans et.stack.symm)
  have prep : PublicRegisters [] (entered s) (entered t) := ⟨entryPC, entrySP, by simp⟩
  have data := gate_flow prep (ps.live.trans es.live) (pt.live.trans et.live)
  have prepPC := ps.pc.trans ((congrArg (· + 28#64) entryPC).trans pt.pc.symm)
  have prepSP := ps.stack.trans (entrySP.trans pt.stack.symm)
  have cmp := compare_events prepPC prepSP
  have cs0 := compare_effect (runDecoded prepareGate (entered s))
  have ct0 := compare_effect (runDecoded prepareGate (entered t))
  have cmpPC : (comparedGate (entered s)).pc = (comparedGate (entered t)).pc :=
    cs0.pc.trans ((congrArg (· + 16#64) prepPC).trans ct0.pc.symm)
  have cmpSP : (comparedGate (entered s)).sp = (comparedGate (entered t)).sp :=
    cs0.stack.trans (prepSP.trans ct0.stack.symm)
  have selPC : (selectedGate (entered s)).pc = (selectedGate (entered t)).pc := by
    unfold selectedGate
    rw [gate_selected, gate_selected]
    exact congrArg (· + 4#64) cmpPC
  have selSP : (selectedGate (entered s)).sp = (selectedGate (entered t)).sp := by
    unfold selectedGate
    rw [gate_selected, gate_selected]
    exact cmpSP
  have gs := native_gate cs
  have gt := native_gate ct
  have endPC : (tested s).pc = (tested t).pc := by rw [gs.pc, gt.pc, es.value, et.value, acceptance, entryPC]
  have endSP : (tested s).sp = (tested t).sp := gs.stack.trans (entrySP.trans gt.stack.symm)
  have br : instructionObservation rejectGate (selectedGate (entered s)) =
      instructionObservation rejectGate (selectedGate (entered t)) := by
    rw [branch_event, branch_event, selPC, selSP]
    have pc : (runDecoded gate (entered s)).pc = (runDecoded gate (entered t)).pc := endPC
    have sp : (runDecoded gate (entered s)).sp = (runDecoded gate (entered t)).sp := endSP
    rw [pc, sp]
  unfold gate
  simp only [decodedEvents_append]
  rw [gate_tail, gate_tail]
  change decodedEvents prepareGate (entered s) = decodedEvents prepareGate (entered t) at data
  rw [data, cmp, select_event, select_event, cmpPC, cmpSP, br]

end Crypto.Secp256k1.ECDH.ARM64

import Proofs.Secp256k1PublicKey.ARMAcceptReplay
import Proofs.P256ModPow.ARMPublicFlow

namespace Crypto.Secp256k1.PublicKey.ARM64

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

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

private def openingFlow : PublicFlow :=
  [(pointerCode[0]!, [19, 1]), (pointerCode[1]!, [19])] ++ fixedRegisters [19] loadKey

def preDecision : List Instr := prepareGate

private def gateFlow : PublicFlow :=
  fixedRegisters [] ([rejectStatus] ++ combine) ++
    [(loadOrder[0]!, [17])] ++ fixedRegisters [17] (loadOrder.drop 1)

private def copyFlow (dst src : BitVec 12) : PublicFlow :=
  let code := tableCopy dst src
  [(code[0]!, [13, 17]), (code[1]!, [13, 14, 17])] ++
    fixedRegisters [13, 14, 17] (code.drop 2)

private def setupFlow : PublicFlow :=
  [(storeScalar[0]!, [15])] ++ fixedRegisters [15] (storeScalar.drop 1) ++
    fixedRegisters [17] (locate 0x1ba0#64) ++ copyFlow 32 0 ++ copyFlow 64 32 ++
    fixedRegisters [17] (locate 0x1a9c#64) ++ copyFlow 96 40

private def emitFlow (inp out : BitVec 12) : PublicFlow :=
  let code := emitCoordinate inp out
  [(code[0]!, [15, 20]), (code[1]!, [15, 20]), (code[2]!, [20]), (code[3]!, [15, 20])] ++
    fixedRegisters [15, 20] (code.drop 4)

private def serializeFlow : PublicFlow :=
  fixedRegisters [20] outputTag ++ emitFlow 224 1 ++
    fixedRegisters [] [.moveWide .W64 .MOVZ .x0 0 0]

private theorem flow_trace (flow : PublicFlow) {known : List (BitVec 5)} {s t : State} {code : List Instr}
    (checked : operations flow = code ∧ checkedFlow known flow = true ∧ needsFlags (operations flow) = false)
    (same : PublicRegisters known s t) (ls : (runDecoded code s).status = .Running)
    (lt : (runDecoded code t).status = .Running) : decodedEvents code s = decodedEvents code t := by
  obtain ⟨ops, check, noFlags⟩ := checked
  have trace := (paired_flow flow same (fun h => by rw [noFlags] at h; contradiction) check
    (ops.symm ▸ ls) (ops.symm ▸ lt)).1
  rwa [ops] at trace

private theorem frame_event {base : BitVec 64} {s : State} (c : Entry base s) :
    decodedEvents (callerEnter 288) s = frameEnterEvents s.pc s.sp 96#64 ++
      [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 384#64, []⟩] := by
  rw [callerEnter, decodedEvents_append, save_code_events _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c),
    enter_code _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c)]
  change frameEnterEvents s.pc s.sp 96#64 ++ [instructionObservation (subImm .sp .sp 288) (enteredState s 96#64)] = _
  unfold instructionObservation
  change frameEnterEvents s.pc s.sp 96#64 ++
    [⟨(enteredState s 96#64).pc, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 288) (enteredState s 96#64)).pc,
     (enteredState s 96#64).sp, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 288) (enteredState s 96#64)).sp, []⟩] = _
  rw [reserve_locals]
  have p : (reserveLocals (enteredState s 96#64) 288).pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    bv_omega
  have sp : (reserveLocals (enteredState s 96#64) 288).sp = s.sp - 384#64 := by
    change s.sp - 96#64 - 288#64 = _
    bv_omega
  rw [p, sp]
  rfl

private theorem opening_trace_shape (s : State) :
    decodedEvents openingCode s =
      decodedEvents (callerEnter 288) s ++ decodedEvents (pointerCode ++ loadKey) (framed s) := by
  unfold openingCode
  rw [List.append_assoc, decodedEvents_append]
  rfl

attribute [local irreducible] runDecoded decodedEvents

theorem opening_flow {base : BitVec 64} {s t : State} (cs : Entry base s) (ct : Entry base t)
    (same : PublicRegisters [0, 1] s t) : decodedEvents openingCode s = decodedEvents openingCode t := by
  have stateS := framed_effect cs
  have stateT := framed_effect ct
  have pub : PublicRegisters [0, 1] (framed s) (framed t) := by
    refine ⟨stateS.pc.trans ((congrArg (· + 32#64) same.pc).trans stateT.pc.symm),
      stateS.stack.trans ((congrArg (· - 384#64) same.stack).trans stateT.stack.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h <;> subst r
    · exact stateS.input.trans ((same.values 0 (by simp)).trans stateT.input.symm)
    · exact stateS.output.trans ((same.values 1 (by simp)).trans stateT.output.symm)
  have tail := flow_trace openingFlow (code := pointerCode ++ loadKey) (by decide +kernel) pub
    (show (runDecoded (pointerCode ++ loadKey) (framed s)).status = .Running by
      rw [run_append]; exact (enter_native cs).live)
    (show (runDecoded (pointerCode ++ loadKey) (framed t)).status = .Running by
      rw [run_append]; exact (enter_native ct).live)
  rw [opening_trace_shape, opening_trace_shape, frame_event cs, frame_event ct, same.pc, same.stack, tail]

theorem gate_flow {s t : State} (same : PublicRegisters [] s t)
    (ls : (runDecoded preDecision s).status = .Running) (lt : (runDecoded preDecision t).status = .Running) :
    decodedEvents preDecision s = decodedEvents preDecision t :=
  flow_trace gateFlow (by decide +kernel) same ls lt

theorem setup_flow {s t : State} (same : PublicRegisters [] s t)
    (ls : (runDecoded setupMul s).status = .Running) (lt : (runDecoded setupMul t).status = .Running) :
    decodedEvents setupMul s = decodedEvents setupMul t :=
  flow_trace setupFlow (by decide +kernel) same ls lt

theorem serializer_flow {s t : State} (same : PublicRegisters [20] s t)
    (ls : (runDecoded successCode s).status = .Running) (lt : (runDecoded successCode t).status = .Running) :
    decodedEvents successCode s = decodedEvents successCode t :=
  flow_trace serializeFlow (by decide +kernel) same ls lt

end Crypto.Secp256k1.PublicKey.ARM64

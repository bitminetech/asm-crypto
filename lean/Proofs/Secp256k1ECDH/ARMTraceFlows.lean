import Proofs.Secp256k1ECDH.ARMAcceptReplay
import Proofs.P256ModPow.ARMPublicFlow

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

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

def preDecision : List Instr := prepareGate

private def gateFlow : PublicFlow :=
  fixedRegisters [] ([rejectStatus] ++ combine) ++
    [(loadOrder[0]!, [17])] ++ fixedRegisters [17] (loadOrder.drop 1)

private def setupFlow : PublicFlow :=
  [(storeScalar[0]!, [15])] ++ fixedRegisters [15] (storeScalar.drop 1)

private def emitFlow (inp out : BitVec 12) : PublicFlow :=
  let code := emitCoordinate inp out
  [(code[0]!, [15, 20]), (code[1]!, [15, 20]), (code[2]!, [20]), (code[3]!, [15, 20])] ++
    fixedRegisters [15, 20] (code.drop 4)

private def serializeFlow : PublicFlow :=
  fixedRegisters [20] outputTag ++ emitFlow 224 1 ++
    fixedRegisters [] [.moveWide .W64 .MOVZ .x0 0 0]

theorem flow_trace (flow : PublicFlow) {known : List (BitVec 5)} {s t : State} {code : List Instr}
    (checked : operations flow = code ∧ checkedFlow known flow = true ∧ needsFlags (operations flow) = false)
    (same : PublicRegisters known s t) (ls : (runDecoded code s).status = .Running)
    (lt : (runDecoded code t).status = .Running) : decodedEvents code s = decodedEvents code t := by
  obtain ⟨ops, check, noFlags⟩ := checked
  have trace := (paired_flow flow same (fun h => by rw [noFlags] at h; contradiction) check
    (ops.symm ▸ ls) (ops.symm ▸ lt)).1
  rwa [ops] at trace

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

end Crypto.Secp256k1.ECDH.ARM64

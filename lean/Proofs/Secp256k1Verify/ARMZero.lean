import Proofs.Secp256k1Verify.ARMSaved

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (combine)

private def combined (s : State) : State :=
  let lo := s.writeReg64 .x13 ((limbs s).low ||| (limbs s).midLow)
  let hi := lo.writeReg64 .x14 ((limbs s).midHigh ||| (limbs s).high)
  (hi.writeReg64 .x13 (limbOr (limbs s))).setPC (s.pc + 12#64)

private theorem combine_effect (s : State) : runDecoded combine s = combined s := by
  simp (config := {decide := true}) [combine, combined, limbs, limbOr, runDecoded, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.or_assoc]


theorem zero_branch (n : BitVec 64) (s : State) :
    runDecoded [Instr.cbz .W64 false .x13 n] s =
      s.setPC (s.pc + if s.readReg64 .x13 = 0#64 then n else 4#64) := by
  by_cases h : s.readReg64 .x13 = 0#64
  · have read : s.readReg .W64 .x13 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [runDecoded, execInstWithSvc, read, h, State.setPC]
  · have read : s.readReg .W64 .x13 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [runDecoded, execInstWithSvc, read, h, State.advancePC, State.setPC]

theorem zero_effect (first : Bool) (s : State) (live : s.status = .Running) :
    GateResult s (runDecoded (zeroGate first) s)
      (s.pc + if (limbs s).value = 0 then (if first then 664#64 else 580#64) else 16#64) := by
  rw [zeroGate,run_append,zero_branch,combine_effect]
  have test : (combined s).readReg64 .x13 = limbOr (limbs s) := by
    simp (config := {decide := true}) [combined,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
  rw [test]
  refine ⟨?_,?_,rfl,?_⟩
  · constructor <;> simp (config := {decide := true}) [combined,State.readReg64,State.writeReg64,
      State.setPC,RegFile.read,RegFile.write,live]
  · simp (config := {decide := true}) [combined,limbs,State.readReg64,State.writeReg64,
      State.setPC,RegFile.read,RegFile.write]
  · simp only [State.setPC,limbOr_zero]
    change s.pc + 12#64 + _ = _
    cases first <;> split <;> simp [BitVec.add_assoc]

end Crypto.Secp256k1.Verify.ARM64

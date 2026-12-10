import Proofs.BlsG1InSubgroup.ARMFieldRun

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open EthLib.Base.ByteOrder (ofLE toLE)
open scoped EthLib.Cryptography.Bls.Fp

namespace FieldMul

open Crypto.BlsFpMul.ARM64 (tableInput frameMemory frameAddress)
open Crypto.BlsFpMul.ARM64.StandardCall

theorem serial_frame {base : Word} (call : Call base) (byte : Word)
    (resultOutside : ¬ (fieldRegion (resultAddr call.cpu)).Contains byte)
    (stackOutside : ¬ (stackRegion call.cpu).Contains byte) :
    (run call.cpu).mem.cells byte = call.cpu.mem.cells byte := by
  obtain ⟨_, facts⟩ := callSerialFacts call
  have away : 48 ≤ (byte - resultAddr call.cpu).toNat :=
    caller_outside_delta _ call.resultExtent byte resultOutside
  rw [facts.memory, BlsFpNeg.ARM64.writeWords,
    writeWords_outside _ _ _ 6 byte away]
  unfold frameMemory
  exact writeWords_outside _ _ _ 4 byte (caller_outside_delta _ call.stackExtent byte stackOutside)

theorem ethlib_residue {base : Word} (call : Call base) (result : CallResult call (run call.cpu)) :
    fieldValue (run call.cpu).mem (resultAddr call.cpu) =
      fromFp (toFp (fieldValue call.cpu.mem (leftAddr call.cpu)) *
        toFp (fieldValue call.cpu.mem (rightAddr call.cpu))) := by
  have byteAgreement := congrArg ofLE result.fieldValue
  change (tableInput (run call.cpu).mem (resultAddr call.cpu)).value = _
  rw [BlsFpNeg.ofLE_words] at byteAgreement
  rw [BlsFpMul.ethlibBytes, BlsFpNeg.ofLE_words, BlsFpNeg.ofLE_words] at byteAgreement
  rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt (by
    refine lt_trans (toFp _ * toFp _).lt ?_
    decide +kernel)] at byteAgreement
  exact byteAgreement

end FieldMul

namespace FieldAdd

open Crypto.BlsFpAdd.ARM64.Standard
open Crypto.ARM64.Imported (runDecoded)

theorem serial_frame {base : Word} (call : Call base) (byte : Word)
    (outside : ¬ (fieldRegion (resultAddr call.cpu)).Contains byte) :
    (runDecoded fullCode call.cpu).mem.cells byte = call.cpu.mem.cells byte := by
  rw [(serial_result call).memory, BlsFpNeg.ARM64.writeWords]
  exact writeWords_outside _ _ _ 6 byte (caller_outside_delta _ call.resultExtent byte outside)

theorem ethlib_residue {base : Word} (call : Call base) :
    fieldValue (runDecoded fullCode call.cpu).mem (resultAddr call.cpu) =
      fromFp (toFp (fieldValue call.cpu.mem (leftAddr call.cpu)) +
        toFp (fieldValue call.cpu.mem (rightAddr call.cpu))) := by
  have result := transport_result call (serial_result call) rfl (fun _ _ => rfl)
  have computed := result.fieldValue
  rw [BlsFpAdd.ethlibReference, BlsFpNeg.ofLE_words, BlsFpNeg.ofLE_words] at computed
  exact computed

end FieldAdd

end Crypto.BlsG1InSubgroup.ARM64

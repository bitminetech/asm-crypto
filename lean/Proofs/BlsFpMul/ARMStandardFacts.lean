import Proofs.BlsFpMul.ARMStandardAuthority
namespace Crypto.BlsFpMul.ARM64.StandardCall

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters RegisterFrame)

attribute [local irreducible] runDecoded stagedCode

structure CallSerialFacts {base : Address} (c : Call base) (serialState : Arm64.State) (result : Words) : Prop where
  value : result.value =
    referenceValue (tableInput c.cpu.mem (leftAddr c.cpu)).value (tableInput c.cpu.mem (rightAddr c.cpu)).value
  memory : serialState.mem =
    Crypto.BlsFpNeg.ARM64.writeWords (frameMemory c.cpu) (resultAddr c.cpu) result
  returnPC : serialState.pc = c.cpu.readReg64 .lr
  running : serialState.status = .Running
  returnStatus : serialState.readReg64 .x0 = 0
  abi : ModeledCPUABI c.cpu serialState

theorem callSerialFacts {base : Address} (c : Call base) :
    ∃ result, CallSerialFacts c (run c.cpu) result := by
  obtain ⟨result, value, memory, ret, stack, status, zero, r19, r20, r21, r22⟩ := staged_serial c.cpu c.operands
  exact ⟨result, value, memory, ret, status.trans c.live, zero, staged_abi c.cpu c.operands⟩


abbrev SerialFacts {base : Address} (c : Invocation base) (out : Arm64.State) (result : Words) : Prop :=
  CallSerialFacts c.toCall out result

theorem serialFacts {base : Address} (c : Invocation base) :
    ∃ result, SerialFacts c (run c.cpu) result :=
  callSerialFacts c.toCall

end Crypto.BlsFpMul.ARM64.StandardCall

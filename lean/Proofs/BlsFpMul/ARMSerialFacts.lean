import Proofs.BlsFpMul.ARMPath
namespace Crypto.BlsFpMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters RegisterFrame)

attribute [local irreducible] runDecoded code

structure SerialFacts {base : Address} (c : Invocation base) (serialState : Arm64.State) (result : Words) : Prop where
  value : result.value =
    referenceValue (tableInput c.cpu.mem (leftAddr c.cpu)).value (tableInput c.cpu.mem (rightAddr c.cpu)).value
  memory : serialState.mem =
    Crypto.BlsFpNeg.ARM64.writeWords (frameMemory c.cpu) (resultAddr c.cpu) result
  returnPC : serialState.pc = c.cpu.readReg64 .lr
  running : serialState.status = .Running
  abi : ModeledCPUABI c.cpu serialState

theorem serialFacts {base : Address} (c : Invocation base) :
    ∃ result, SerialFacts c (run c.cpu) result := by
  obtain ⟨result, value, memory, ret, stack, status, r19, r20, r21, r22⟩ := serial c.cpu c.operands
  have held := untouched c.cpu
  have callee : nonvolatile (run c.cpu) = nonvolatile c.cpu := by
    funext r
    exact untouched_or_saved c.cpu r r19 r20 r21 r22
  exact ⟨result, value, memory, ret, status.trans c.live, callee, stack, held.vectors, held.fpsr, held.threadPointer⟩

end Crypto.BlsFpMul.ARM64

import Proofs.BlsFpMul.ARMStandardPath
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

theorem transportCall {base : Address} (c : Call base) {serialState out : Arm64.State}
    {result : Words} (facts : CallSerialFacts c serialState result) (states : CPUProjection serialState = CPUProjection out)
    (cells : SameCellsOn (mulScope base c.cpu).protected serialState.mem out.mem) : CallResult c out := by
  have answer := call_result_words c result cells facts.memory
  have held := facts.abi
  refine ⟨?_, ?_, (congrArg Arm64.State.pc states).symm.trans facts.returnPC,
    (congrArg Arm64.State.status states).symm.trans facts.running, ?_, ?_⟩
  · rw [answer]
    rw [ethlib_agreement]
    exact reference_bytes result _ _ facts.value
  · have agree : out.readReg64 .x0 = serialState.readReg64 .x0 := by
      simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 .x0) states).symm
    exact agree.trans facts.returnStatus
  · refine ⟨?_, (congrArg Arm64.State.sp states).symm.trans held.stack,
      (congrArg Arm64.State.vregs states).symm.trans held.vectors,
      (congrArg Arm64.State.fpsr states).symm.trans held.fpsr,
      (congrArg Arm64.State.tpidrEl0 states).symm.trans held.threadPointer⟩
    funext r
    have agree : nonvolatile out r = nonvolatile serialState r := by
      unfold nonvolatile
      simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 (.gpr (BitVec.ofNat 5 (18 + r.val)))) states).symm
    exact agree.trans (congrFun held.nonvolatile r)
  · intro p held outside scratch
    refine (cells p held).symm.trans ?_
    rw [facts.memory, Crypto.BlsFpNeg.ARM64.writeWords,
      writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent _ outside)]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.stackExtent _ scratch)


theorem transport {base : Address} (c : Invocation base) {serialState out : Arm64.State}
    {result : Words} (facts : SerialFacts c serialState result) (states : CPUProjection serialState = CPUProjection out)
    (cells : SameCellsOn (mulScope base c.cpu).protected serialState.mem out.mem) : MulResult c out :=
  transportCall c.toCall facts states cells

end Crypto.BlsFpMul.ARM64.StandardCall

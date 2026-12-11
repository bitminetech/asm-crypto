import Proofs.Ed25519PointEncode.ARM64ReturnTrace
import Proofs.Ed25519PointEncode.ARM64PackedFields

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.Ed25519.FePow.ARM64 (fieldAt field_eq_of_cells)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem)
open Crypto.Poly1305.ARM64 (modeled_abi_from_saved)

def instructionBound := coreBound + 14

structure ReferenceResult {base : Word} (c : Invocation base) (out : State) : Prop where
  encoding : fieldAt out (outputRegion c.cpu).base = (reference (pointAt c.cpu)).2
  status : out.readReg64 .x0 = 0#64
  live : out.status = .Running
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  sp : out.sp = c.cpu.sp
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  frame : ∀ p, (borrow base c.cpu).protected p → ¬(borrow base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem serial_reference {base : Word} (c : Invocation base) :
    ∃ out seen, NativePath base (stationary (borrow base c.cpu)) 0 c.cpu seen out ∧
      seen.length ≤ instructionBound ∧ ReferenceResult c out ∧
      ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨setup, start, setupLength, _, setupOwned⟩ := callerPrefix c 0
  obtain ⟨powered, inverse, power, powerLength, powResult, pre, original, savedByPow, powerOwned⟩ := powerTail c
  have invert := NativePath.fromSerial powerPrograms power powerOwned (0 + setup.length)
  have pointKept (p : Word) (h : (inputRegion c.cpu).Contains p) :
      powered.mem.cells p = c.cpu.mem.cells p := by
    have read : readFootprint base c.cpu p := .inr (.inr (.inr (.inr (.inr h))))
    exact original p (.inl read) (fun stack => c.stackShared p stack read)
  obtain ⟨prepared, fields, fieldPath, fieldLength, tail, zero, packed, keptSave, fieldOwned⟩ :=
    fieldSeriesPacked pre (powerValueInLocals c powered powResult) pointKept (0 + (setup ++ inverse).length)
  let coreSeen := (setup ++ inverse) ++ fields
  have beforeStore := (start.append invert).append fieldPath
  obtain ⟨stores, write, writeLength, _, writeOwned⟩ := storeRoutine tail (0 + coreSeen.length)
  obtain ⟨restore, leave, leaveLength, _, leaveOwned⟩ :=
    returnRoutine tail (0 + (coreSeen ++ stores).length)
  have whole := (beforeStore.append write).append leave
  have owned := ownership_append (ownership_append
    (ownership_append (ownership_append setupOwned powerOwned) fieldOwned) writeOwned) leaveOwned
  have saved : SameCellsOn (saveRegion c.cpu).Contains prepared.mem (frameMem c.cpu 96#64) := by
    intro p h
    exact (keptSave p h).trans ((savedByPow p h).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) (powerEntry_arguments c).memory))
  obtain ⟨exitPC, live, sp, status, memory, savedRegs⟩ := returnRegisters tail saved zero
  have platform := platformCompose tail.platform (storeAndReturnPlatform prepared)
  have abi := modeled_abi_from_saved platform sp savedRegs
  refine ⟨_, _, whole, ?_, ⟨?_, status, live, exitPC, abi, sp, savedRegs, ?_⟩, owned⟩
  · unfold instructionBound coreBound
    simp only [coreSeen, List.length_append]
    omega
  · unfold fieldAt
    rw [memory, storeBytes tail, packed]
  · intro p held untouched
    exact whole.keepsCells _ (fun ev hit _ wrote => (owned ev hit).2.1 _ wrote) p held untouched

theorem actual_reference {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True)) :
    ∃ out seen, NativePath base env 0 c.cpu seen out ∧ seen.length ≤ instructionBound ∧
      ReferenceResult c out ∧ ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨serial, seen, run, bound, value, owned⟩ := serial_reference c
  obtain ⟨out, actual, cpu, cells⟩ := run.rebase value.live owned env c.cpu rfl (fun _ _ => rfl)
  have encoding := field_eq_of_cells out serial (outputRegion c.cpu).base (fun i =>
    (cells _ (.inr (.inr (caller_region_contains_offset _ c.outputFits i.val i.isLt)))).symm)
  have regs (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    rw [← projection_read64 out, ← cpu, projection_read64]
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, (congrArg State.sp cpu).symm.trans value.sp, ?_, ?_, ?_⟩
    · funext i
      exact (regs _).trans (congrFun value.abi.nonvolatile i)
    · exact (congrArg State.vregs cpu).symm.trans value.abi.vectors
    · exact (congrArg State.fpsr cpu).symm.trans value.abi.fpsr
    · exact (congrArg State.tpidrEl0 cpu).symm.trans value.abi.threadPointer
  refine ⟨out, seen, actual, bound, ⟨encoding.trans value.encoding, (regs _).trans value.status,
    (congrArg State.status cpu).symm.trans value.live, (congrArg State.pc cpu).symm.trans value.returns, abi,
    (congrArg State.sp cpu).symm.trans value.sp, fun i => (regs _).trans (value.saved i), ?_⟩, owned⟩
  exact fun p held untouched => (cells p held).symm.trans (value.frame p held untouched)

end Crypto.Ed25519.PointEncode.ARM64

import Proofs.Ed25519PointAdd.ARM64Ambient
import Proofs.Ed25519PointDouble.ARM64Ambient

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_sp view_reg view_scoped restore_linked_path)
open Crypto.HMACSHA256.ARM64 (savedRegister)

section Double

open Crypto.Ed25519.PointDouble.ARM64

-- Rebase the verified point routine onto the caller's permissions before
-- composing its execution and footprint with the scalar loop.
theorem doubling {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (image base) c.cpu events out ∧ events.length ≤ 1440 ∧
      SerialResult c out ∧
      (∀ p, ¬(borrow base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ ev ∈ events, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨small, events, run, count, result⟩ := serial_doubling c.clipped
  have owned := run.borrowed_accesses (view_scoped (borrow base c.cpu) c.cpu.mem)
  obtain ⟨out, path, endpoint, outside⟩ := restore_linked_path run c.cpu rfl
  have src : input c.clipped.cpu = input c.cpu := by
    unfold input
    change pointAt (view (borrow base c.cpu) c.cpu) (inputRegion (view (borrow base c.cpu) c.cpu)).base = _
    rw [viewInputRegion, viewPoint]
  have dst : output c.clipped.cpu small = output c.cpu out := by
    unfold output
    rw [show outputRegion c.clipped.cpu = outputRegion c.cpu from viewOutputRegion _ _, endpoint, viewPoint]
  have regs (r : Reg) : out.readReg64 r = small.readReg64 r := by rw [endpoint, view_reg]
  have sp : out.sp = c.cpu.sp := by simpa [endpoint, view_sp] using result.stack
  have saved (i : Fin 12) : out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) :=
    (regs _).trans ((result.saved i).trans (view_reg _ _ _))
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, sp, ?_, ?_, ?_⟩
    · funext i
      exact (regs _).trans ((congrFun result.abi.nonvolatile i).trans (view_reg _ _ _))
    · simpa [endpoint, view] using result.abi.vectors
    · simpa [endpoint, view] using result.abi.fpsr
    · simpa [endpoint, view] using result.abi.threadPointer
  refine ⟨out, events, path, count, ⟨?_, ?_, ?_, (regs _).trans result.status,
    ?_, sp, ?_, abi, saved⟩, outside, owned⟩
  · simpa only [src, dst] using result.coordinates
  · simpa only [dst] using result.valid
  · simpa only [src, dst] using result.affine
  · simpa [endpoint, view] using result.running
  · simpa [endpoint, view, view_reg] using result.link

end Double

section Add

open Crypto.Ed25519.PointAdd.ARM64

-- Rebase the verified point routine onto the caller's permissions before
-- composing its execution and footprint with the scalar loop.
theorem addition {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (image base) c.cpu events out ∧ events.length ≤ 1695 ∧
      SerialResult c out ∧
      (∀ p, ¬(borrow base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ ev ∈ events, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨small, events, run, count, result⟩ := serial_addition c.clipped
  have owned := run.borrowed_accesses (view_scoped (borrow base c.cpu) c.cpu.mem)
  obtain ⟨out, path, endpoint, outside⟩ := restore_linked_path run c.cpu rfl
  have src : input c.clipped.cpu = input c.cpu := by
    unfold input
    change pointAt (view (borrow base c.cpu) c.cpu) (inputRegion (view (borrow base c.cpu) c.cpu)).base = _
    rw [viewInputRegion, viewPoint]
  have dst : output c.clipped.cpu small = output c.cpu out := by
    unfold output
    rw [show outputRegion c.clipped.cpu = outputRegion c.cpu from viewOutputRegion _ _, endpoint, viewPoint]
  have right : rightInput c.clipped.cpu = rightInput c.cpu := by
    unfold rightInput
    change pointAt (view (borrow base c.cpu) c.cpu) (rightRegion (view (borrow base c.cpu) c.cpu)).base = _
    rw [viewRightRegion, viewPoint]
  have regs (r : Reg) : out.readReg64 r = small.readReg64 r := by rw [endpoint, view_reg]
  have sp : out.sp = c.cpu.sp := by simpa [endpoint, view_sp] using result.stack
  have saved (i : Fin 12) : out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) :=
    (regs _).trans ((result.saved i).trans (view_reg _ _ _))
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, sp, ?_, ?_, ?_⟩
    · funext i
      exact (regs _).trans ((congrFun result.abi.nonvolatile i).trans (view_reg _ _ _))
    · simpa [endpoint, view] using result.abi.vectors
    · simpa [endpoint, view] using result.abi.fpsr
    · simpa [endpoint, view] using result.abi.threadPointer
  refine ⟨out, events, path, count, ⟨?_, ?_, ?_, (regs _).trans result.status,
    ?_, sp, ?_, abi, saved⟩, outside, owned⟩
  · simpa only [src, dst, right] using result.coordinates
  · simpa only [dst] using result.valid
  · simpa only [src, dst, right] using result.affine
  · simpa [endpoint, view] using result.running
  · simpa [endpoint, view, view_reg] using result.link

end Add

end Crypto.Ed25519.PointMul.ARM64

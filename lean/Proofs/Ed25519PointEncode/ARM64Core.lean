import Proofs.Ed25519PointEncode.ARM64CallerPrefix

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)

def coreBound := 14 + Crypto.Ed25519.FePow.ARM64.instructionBound + 380

theorem callerCore {base : Word} (c : Invocation base) :
    ∃ out seen, NativePath base (stationary (borrow base c.cpu)) 0 c.cpu seen out ∧
      seen.length ≤ coreBound ∧ EncoderTail c out 112 ∧ out.readReg64 .x0 = 0#64 ∧
      ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨setup, start, prefixLength, _, prefixOwned⟩ := callerPrefix c 0
  obtain ⟨powered, invert, power, powerLength, _, pre, _, _, powerOwned⟩ := powerTail c
  have compute := NativePath.fromSerial powerPrograms power powerOwned (0 + setup.length)
  obtain ⟨_, _, _, out, fields, tail, fieldLength, _, _, _, _, _, _, _, post, zero, fieldOwned⟩ :=
    fieldSeries pre (0 + (setup ++ invert).length)
  have path := (start.append compute).append tail
  exact ⟨out, _, path,
    by unfold coreBound; simp only [List.length_append]; omega,
    post, zero, ownership_append (ownership_append prefixOwned powerOwned) fieldOwned⟩

theorem scheduledCore {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True)) :
    ∃ serial out seen, NativePath base env 0 c.cpu seen out ∧ seen.length ≤ coreBound ∧
      EncoderTail c serial 112 ∧ out.readReg64 .x0 = 0#64 ∧ CPUProjection serial = CPUProjection out ∧
      SameCellsOn (borrow base c.cpu).protected serial.mem out.mem ∧
      ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨serial, seen, path, bound, prepared, zero, owned⟩ := callerCore c
  obtain ⟨out, schedule, regs, cells⟩ := path.rebase prepared.live owned env c.cpu rfl (fun _ _ => rfl)
  have status : out.readReg64 .x0 = 0#64 := by
    rw [← projection_read64 out, ← regs, projection_read64, zero]
  exact ⟨serial, out, seen, schedule, bound, prepared, status, regs, cells, owned⟩

end Crypto.Ed25519.PointEncode.ARM64

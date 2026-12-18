import Proofs.BlsSimpleSwu.RISCVWrite
import Proofs.BlsSimpleSwu.RISCVMulAdmission

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFpNeg.ARM64 (readWords)

namespace MulCall

open Crypto.BlsFp2MulStandard.RISCV64 (full_execution clipped restore_path NativeResult trace parameters)
open Crypto.BlsFp2MulStandard.RISCV64 renaming layout → calleeLayout
open Crypto.BlsFp2MulStandard (ethlibReference)

theorem serial {base : Addr} (c : BlsFp2MulStandard.RISCV64.Resources base) :
    ∃ out, BlsFp2MulStandard.RISCV64.Path c.cpu c.cpu (trace (clipped c).cpu) out ∧ NativeResult c out ∧
      ∀ p, ¬(parameters c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let localCall := clipped c
  obtain ⟨path, native⟩ := full_execution localCall
  have atEntry : localCall.cpu = Crypto.BlsFp6Mul.RISCV64.view (parameters c.cpu) c.cpu := rfl
  obtain ⟨serial, actualPath, endView, unchanged⟩ := restore_path path atEntry
  have finalPath : BlsFp2MulStandard.RISCV64.Path c.cpu c.cpu (trace localCall.cpu) serial := actualPath.rebase (by intro id; cases id <;> rfl)
  have actualResult : NativeResult c serial := by
    rw [endView] at native
    have value := native.value
    change (coeffs (Crypto.BlsFp6Mul.RISCV64.restrictMem (parameters c.cpu) serial.mem) (calleeLayout c.cpu).destination).values =
      ethlibReference (coeffs (Crypto.BlsFp6Mul.RISCV64.restrictMem (parameters c.cpu) c.cpu.mem) (calleeLayout c.cpu).left).bytes
        (coeffs (Crypto.BlsFp6Mul.RISCV64.restrictMem (parameters c.cpu) c.cpu.mem) (calleeLayout c.cpu).right).bytes at value
    simp only [coeffs, readWords, Crypto.BlsFp6Mul.RISCV64.restricted_read64] at value
    exact ⟨value, native.status, native.returns, native.stack, native.saved, native.platform,
      fun p _ away => unchanged p away⟩
  exact ⟨serial, finalPath, actualResult, unchanged⟩

end MulCall

theorem embed_mul {origin entry s t : CPU} {events : List (List Access)}
    (pc : entry.pc = mulAt origin.pc) (path : BlsFp2MulStandard.RISCV64.Path entry s events t) :
    Trail origin s events t := by
  have addr (i : BlsFp2MulStandard.RISCV64.Image) : i.addr entry = (Image.multiply i).address origin := by
    cases i <;> simp only [BlsFp2MulStandard.RISCV64.Image.addr,pc] <;> rfl
  induction path with
  | nil => exact .wrapper (.nil _)
  | segment i step _ ih =>
    rw [addr] at step
    exact .append (.segment (.multiply i) i.verified step) ih

#print axioms MulCall.serial
#print axioms embed_mul

end Crypto.BlsSimpleSwu.RISCV64

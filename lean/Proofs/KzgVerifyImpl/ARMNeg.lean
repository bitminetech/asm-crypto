import Proofs.KzgVerifyImpl.Negative
import Proofs.KzgFrNeg.ARM64Equal

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2700000

namespace Crypto.Kzg.VerifyImpl.ARM64.Neg

open Crypto.KzgFrNeg
open Crypto.KzgFrNeg.ARM64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)

private theorem nth_inside (i : Fin 4) : i.val * 8 + 8 ≤ 32 := by
  have := i.isLt
  omega

private theorem operands {base : Address} (c : Invocation base) : Crypto.KzgFrNeg.ARM64.Operands c.cpu := by
  have table : constantAddr c.cpu = base + BitVec.ofNat 64 arm64ModulusOffset := by
    simp [constantAddr, c.pc]
  refine ⟨fun i => caller_region_read _ _ c.inputExtent c.readInput _ _ (nth_inside i), ?_, ?_,
    fun i => caller_region_write _ _ c.resultExtent c.writeResult _ _ (nth_inside i)⟩
  · intro i
    rw [table]
    exact caller_region_read _ _ c.constantsExtent c.readConstants _ _ (nth_inside i)
  · rw [table]
    exact c.constantsMatch


theorem completed {base : Address} (c : Invocation base) :
    Negated c.cpu.mem (run c.cpu).mem (inputAddr c.cpu) (resultAddr c.cpu) ∧
    (run c.cpu).pc = c.cpu.readReg64 .lr ∧ (run c.cpu).sp = c.cpu.sp ∧
    (run c.cpu).status = .Running ∧ Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu (run c.cpu) := by
  obtain ⟨m,pc,sp,live,spec,_⟩ := serial c.cpu (operands c) c.valid
  exact ⟨Negated.of_write (w := answer c.cpu) c.resultExtent m spec,pc,sp,live.trans c.live,frame c.cpu⟩

theorem replay {base : Address} (c : Invocation base) :
    ∃ events, Replay (image base) c.cpu program events (run c.cpu) :=
  native_trace c.pc c.live c.code (operands c) c.valid

#print axioms completed
#print axioms replay

end Crypto.Kzg.VerifyImpl.ARM64.Neg

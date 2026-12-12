import Proofs.Ed25519PointDecode.ARM64Guard
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (decodeAt callerEnter callerLeave releaseLocals leave_caller)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (savedRegister restoreState restored_register)

def rejectStatus : Instr := .moveWide .W64 .MOVZ .x0 5#16 0

theorem frame_decodes :
    ((List.range 8).mapM fun i => decodeAt program (4 * i)) = some (callerEnter 352#12) := by
  decide +kernel

theorem reject_decodes :
    ((List.range 9).mapM fun i => decodeAt program (712 + 4 * i)) =
      some (rejectStatus :: callerLeave 352#12) := by
  decide +kernel

theorem rejectReturn_effect (s : State)
    (aligned : (((s.sp + 352#64) &&& 15#64) == 0#64) = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := runDecoded (rejectStatus :: callerLeave 352#12) s
    t.pc = s.mem.read64 (s.sp + 352#64 + 8#64) ∧ t.mem = s.mem ∧
    t.status = s.status ∧ t.readReg64 .x0 = 5#64 ∧ t.sp = s.sp + 448#64 ∧
    ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
      s.mem.read64 (s.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) := by
  let withStatus := execInstWithSvc noSyscalls rejectStatus s
  have final : runDecoded (rejectStatus :: callerLeave 352#12) s =
      restoreState (releaseLocals withStatus 352#12) 96#64 :=
    leave_caller withStatus 352#12 aligned canRead
  dsimp only
  rw [final]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change s.sp + 352#64 + 96#64 = s.sp + 448#64
    bv_omega
  · intro i
    exact restored_register _ _ i

end Crypto.Ed25519.PointDecode.ARM64

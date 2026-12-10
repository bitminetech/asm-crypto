import Proofs.BlsG1Mul.ARMStandardOneReady
import Proofs.BlsG1Mul.ARMStandardZeroReplay
import Proofs.BlsG1Mul.ARMZeroSaved
import Proofs.BlsG1AddAffine.ARMZeroOutput

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_write caller_outside_delta runDecoded)
open Crypto.BlsG1Neg.ARM64 (copyRegion)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_outside)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

theorem zero_ready {base : Word} {s : State} {off : BitVec 12} {site : Nat}
    (checked : Crypto.Poly1305.ARM64.checkStraightLine program site (zeroCode off) = true)
    (pc : s.pc = base + BitVec.ofNat 64 site) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (code : AddCode base s)
    (slotValid : (copyRegion (destination s off) 3).Valid)
    (slotInside : ∀ p, (copyRegion (destination s off) 3).Contains p → (activeStack s).Contains p) :
    let out := runDecoded (zeroCode off) s
    LinkedExecution base s (decodedEvents (zeroCode off) s) out ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc+16#64 ∧ RegisterFrame nativeSaved s out ∧
    fieldValue out.mem (destination s off) = 0 ∧ Workspace out ∧ AddCode base out ∧
    (∀ p, ¬(copyRegion (destination s off) 3).Contains p → out.mem.cells p = s.mem.cells p) := by
  have grants : ∀ i : Fin 6, s.mem.canWrite (s.sp + off.zeroExtend 64 + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    intro i
    exact caller_region_write _ _ slotValid (fun p hit => work.write p (slotInside p hit)) _ _
      (by change 8 * i.val + 8 ≤ 48; have := i.isLt; omega)
  have result := zero_output s off grants
  have path := zero_replay checked pc loaded live grants
  have outside (p : Word) (away : ¬(copyRegion (destination s off) 3).Contains p) :
      (runDecoded (zeroCode off) s).mem.cells p = s.mem.cells p := by
    rw [result.memory]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ slotValid p away)
  have global (p : Word) (away : ¬(activeStack s).Contains p) :
      (runDecoded (zeroCode off) s).mem.cells p = s.mem.cells p :=
    outside p (fun hit => away (slotInside p hit))
  refine ⟨path, result.stack, result.live, result.pc, zero_saved s off, ?_,
    work.after path result.stack, add_code_after path result.stack global code, outside⟩
  rw [result.memory]
  exact Crypto.BlsG1AddAffine.ARM64.zero_field _ _

#print axioms zero_ready
end Crypto.BlsG1Mul.ARM64.Standard

import Proofs.BlsG1Mul.ARMOneValue
import Proofs.BlsG1Mul.ARMStandardOneReplay
import Proofs.BlsG1Mul.ARMOneNativeSaved
import Proofs.BlsG1Mul.ARMStandardWorkspacePreserve
import Proofs.BlsG1Mul.ARMStandardCodePreserve

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta runDecoded)
open Crypto.BlsG1Neg.ARM64 (WordGrants copyRegion)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_outside)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

/-- One physical constant-pool copy, with grants and frame derived from the workspace. -/
theorem one_ready {base : Word} {s : State} {off : BitVec 12} {delta : Word} {site : Nat}
    (checked : Crypto.Poly1305.ARM64.checkStraightLine program site (oneCode delta off) = true)
    (pc : s.pc = base + BitVec.ofNat 64 site) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (code : AddCode base s)
    (poolEq : pool s delta = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base)
    (slotValid : (copyRegion (destination s off) 3).Valid)
    (slotInside : ∀ p, (copyRegion (destination s off) 3).Contains p → (activeStack s).Contains p) :
    let out := runDecoded (oneCode delta off) s
    LinkedExecution base s (decodedEvents (oneCode delta off) s) out ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc+36#64 ∧ RegisterFrame nativeSaved s out ∧
    fieldValue out.mem (destination s off) = 2^384 % Crypto.BlsFpNeg.modulus ∧
    Workspace out ∧ AddCode base out ∧
    (∀ p, ¬(copyRegion (destination s off) 3).Contains p → out.mem.cells p = s.mem.cells p) := by
  let src := Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)
  let dst := copyRegion (destination s off) 3
  have srcValid : (copyRegion (pool s delta) 3).Valid := by
    rw [poolEq]; exact code.oneValid
  have separate : (copyRegion (pool s delta) 3).Disjoint dst := by
    intro p hit
    apply code.oneAway p
    exact ⟨slotInside p hit.2, by simpa [src, copyRegion, poolEq, Crypto.BlsG1Add.Standard.ARM64.onePool] using hit.1⟩
  have grants : WordGrants s.mem (pool s delta) (destination s off) 6 := by
    intro i hi
    constructor
    · rw [poolEq]
      exact caller_region_read _ _ code.oneValid code.oneRead _ _ (by change 8 * i + 8 ≤ 48; omega)
    · exact caller_region_write _ _ slotValid (fun p hit => work.write p (slotInside p hit)) _ _
        (by change 8 * i + 8 ≤ 48; omega)
  have path := one_replay checked pc loaded live grants
  have frame := one_frame s delta off grants
  have mem := one_memory s delta off srcValid slotValid separate grants
  have value := one_value s delta off srcValid slotValid separate grants
  have outside (p : Word) (away : ¬dst.Contains p) : (runDecoded (oneCode delta off) s).mem.cells p = s.mem.cells p := by
    rw [mem]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ slotValid p away)
  have global (p : Word) (away : ¬(activeStack s).Contains p) :
      (runDecoded (oneCode delta off) s).mem.cells p = s.mem.cells p :=
    outside p (fun hit => away (slotInside p hit))
  refine ⟨path, frame.1, frame.2.1, frame.2.2, one_native_saved s delta off, ?_,
    work.after path frame.1, add_code_after path frame.1 global code, outside⟩
  rw [value, poolEq]
  exact code.one

#print axioms one_ready
end Crypto.BlsG1Mul.ARM64.Standard

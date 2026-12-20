import Proofs.BlsFastAggregateVerifyCached.ARMPrologue
import Proofs.BlsFastAggregateVerifyCached.Frame
import Proofs.BlsFastAggregateVerifyCached.ARMReturn
import Proofs.BlsXmd.ARMExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)

open Crypto.HMACSHA256.ARM64 (frameMem savedRegister restoreState)
open Crypto.Poly1305.ARM64 (releaseLocals)
open Crypto.ARM64.SHA (PreservedVectors)

structure Exit (fast : Bool) (a s : Arm64.State) : Prop where
  valid : (stackRegion a.sp 96).Valid
  stack : s.sp = a.sp - 384#64
  saved : Same (frameMem a 96#64) s.mem (stackRegion a.sp 96)
  aligned : a.spAligned = true
  live : s.status = .Running
  read : ∀ i : Fin 12, s.mem.canRead (a.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : PreservedVectors a s
  scalar : fast = false → s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0

variable {fast : Bool} {a s : Arm64.State}

theorem Exit.saved_word (h : Exit fast a s) (i : Fin 12) :
    s.mem.read64 (a.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      a.readReg64 (savedRegister i.val) := by
  refine (read64_eq_of_cells (n := frameMem a 96#64) _ ?_).trans ?_
  · intro j
    apply h.saved
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ h.valid _ (by
      change 8 * i.val+j.val < 96
      omega)
  · unfold frameMem
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

theorem Exit.unwind (h : Exit fast a s) :
    Crypto.BlsHashToG2Point.ARM64.Returned a (releaseLocals s 288) :=
  finish_effect a s h.stack h.aligned h.live h.read h.saved_word

theorem Exit.abi (h : Exit fast a s) :
    BlsXmd.ARM64.ProfileABI fast a (returned s) := by
  have stack : (releaseLocals s 288).sp = a.sp - 96#64 := by
    change s.sp + 288#64 = _
    rw [h.stack]
    bv_omega
  have saved : BlsXmd.ARM64.Saved a (releaseLocals s 288) := by
    refine ⟨stack,?_,?_,?_⟩
    · rw [Arm64.State.spAligned,stack,
        Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq h.aligned) (by decide)]
      decide
    · intro i
      rw [stack]
      exact h.read i
    · intro i
      rw [stack]
      exact h.saved_word i
  rw [release_frame]
  have eq : Crypto.BlsHashToG2Point.ARM64.returned (releaseLocals s 288) =
      restoreState (releaseLocals s 288) 96#64 :=
    Crypto.HMACSHA256.ARM64.return_code _ _ saved.aligned saved.readable
  rw [eq]
  exact saved.abi h.platform h.vectors h.scalar h.fpsr h.threadPointer

#print axioms Exit.saved_word
#print axioms Exit.unwind
#print axioms Exit.abi

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

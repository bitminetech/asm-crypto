import Proofs.BlsFastVerify.ARMCapture
import Proofs.BlsFastVerify.Trail

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

def stack (s : State) : Stack := ⟨s.sp,288,0,3968⟩
def memory (s : State) : Arm64.Memory := s.mem
def start (s : State) := captured s

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}


open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)
open Crypto.HMACSHA256.ARM64 (frameMem)

theorem spill_valid (room : (stack a).fits) : (stackRegion (a.sp) 96).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by change 96 ≤ 4256;decide) room)

theorem spill_in (_room : (stack a).fits) : Within (stackRegion (a.sp) 96) (saved (stack a)) := by
  have eq : saved (stack a) = stackRegion (a.sp) 96 := by
    unfold saved Stack.localFrame
    rw [stackRegion_slice _ _ _ _ (by change 192 ≤ 288;decide)]
    rfl
  rw [eq]
  exact fun _ hit => hit

theorem spill_full (room : (stack a).fits) : Within (stackRegion (a.sp) 96) (stack a).full :=
  fun p hit => Stack.local_in room p (saved_local room (by change 192 ≤ 288;decide)
    p (spill_in room p hit))

theorem saved_frame (l : Layout) (room : (stack a).fits) (h : CaptureFacts a s) :
    Effect l (stack a) (memory a) (memory s) := by
  unfold memory
  refine ⟨?_,?_⟩
  · rw [h.memory]
    exact ⟨funext (writeWords_perm _ _ _ _),writeWords_canRead _ _ _ _⟩
  · intro p _ _ outside
    have away := fun hit => outside (spill_full room p hit)
    have distance := caller_outside_delta _ (spill_valid room) p away
    rw [h.memory]
    apply writeWords_outside
    exact distance


theorem spill_kept (room : (stack a).fits) (e : CaptureFacts a s)
    (h : Trail l (stack a) (memory s) (memory t)) :
    Unchanged (frameMem a 96#64) (memory t) (stackRegion (a.sp) 96) := by
  have unchanged := h.save.sub (spill_in room)
  unfold memory at unchanged
  rw [e.memory] at unchanged
  exact unchanged

#print axioms spill_valid
#print axioms spill_in
#print axioms spill_full
#print axioms saved_frame
#print axioms spill_kept

end Crypto.BlsFastVerify.ARM64.Stages

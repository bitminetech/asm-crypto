import Proofs.BlsPairingCheck.ARMTravel
import Proofs.BlsPairingCheck.ARMLoopPair

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.HMACSHA256 (stackRegion)

theorem ChildEntry.loop_fits (h : ChildEntry start l i k .miller s) : (BlsMillerLoop.ARM64.stack s).fits :=
  h.space (by change 2912 ≤ 3760;decide)

theorem ChildEntry.loop_inside (h : ChildEntry start l i k .miller s) : Within (BlsMillerLoop.ARM64.stack s).full (stack start).full := by
  rw [miller_stack,h.stack]
  exact Stack.child_in h.fits (by change 2912 ≤ 3760;decide)

theorem ChildEntry.loop_access (h : ChildEntry start l i k .miller s) (pos : 0 < k) (small : k ≤ 4) :
    BlsMillerLoop.Access (BlsMillerLoop.ARM64.buffers s) (BlsMillerLoop.ARM64.stack s).full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have a : MillerArgs l k s := h.args
  rw [a.buffers small]
  exact h.access.miller (Stack.valid h.loop_fits) h.loop_inside pos small

theorem ChildEntry.loop_aligned (h : ChildEntry start l i k .miller s) (small : k ≤ 4) :
    BlsMillerLoop.Aligned (BlsMillerLoop.ARM64.buffers s) := by
  have a : MillerArgs l k s := h.args
  rw [a.buffers small]
  exact h.access.frame.loop_aligned k

theorem ChildEntry.loop_child (h : ChildEntry start l i k .miller s) :
    (BlsMillerLoop.ARM64.stack s).child.toNat % 16 = 0 := by
  have aligned := h.aligned
  have fit := Stack.available h.fits
  change 3760 ≤ (stack start).child.toNat at fit
  change ((s.sp) - 96#64 - 0#64).toNat % 16 = _
  rw [h.stack,BitVec.sub_sub]
  rw [BitVec.toNat_sub_of_le (by change 96 ≤ (stack start).child.toNat;omega)]
  change ((stack start).child.toNat - 96) % 16 = _
  omega

#print axioms ChildEntry.loop_fits
#print axioms ChildEntry.loop_inside
#print axioms ChildEntry.loop_access
#print axioms ChildEntry.loop_aligned
#print axioms ChildEntry.loop_child

end Crypto.BlsPairingCheck.ARM64

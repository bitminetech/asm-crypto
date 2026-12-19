import Proofs.BlsPairingCheck.X86Travel
import Proofs.BlsPairingCheck.X86LoopPair

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.HMACSHA256 (stackRegion)

theorem ChildEntry.loop_fits (h : ChildEntry start auth l i k .miller s) : (BlsMillerLoop.X86_64.stack s).fits :=
  h.space (by change 2776 ≤ 3624;decide)

theorem ChildEntry.loop_inside (h : ChildEntry start auth l i k .miller s) : Within (BlsMillerLoop.X86_64.stack s).full (stack start).full := by
  rw [miller_stack,h.stack]
  exact Stack.child_in h.fits (by change 2776 ≤ 3624;decide)

theorem ChildEntry.loop_access (h : ChildEntry start auth l i k .miller s) (pos : 0 < k) (small : k ≤ 4) :
    BlsMillerLoop.Access (BlsMillerLoop.X86_64.buffers s) (BlsMillerLoop.X86_64.stack s).full (CanRead auth) (CanWrite auth) := by
  have a : MillerArgs l k s := h.args
  rw [a.buffers small]
  exact h.access.miller (Stack.valid h.loop_fits) h.loop_inside pos small

theorem ChildEntry.loop_aligned (h : ChildEntry start auth l i k .miller s) (small : k ≤ 4) :
    BlsMillerLoop.Aligned (BlsMillerLoop.X86_64.buffers s) := by
  have a : MillerArgs l k s := h.args
  rw [a.buffers small]
  exact h.access.frame.loop_aligned k

theorem ChildEntry.loop_child (h : ChildEntry start auth l i k .miller s) :
    (BlsMillerLoop.X86_64.stack s).child.toNat % 16 = 8 := by
  have aligned := h.aligned
  have fit := Stack.available h.fits
  change 3624 ≤ (stack start).child.toNat at fit
  change ((s.regs.get .rsp) - 56#64 - 8#64).toNat % 16 = _
  rw [h.stack,BitVec.sub_sub]
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ (stack start).child.toNat;omega)]
  change ((stack start).child.toNat - 64) % 16 = _
  omega

theorem ChildEntry.loop_placed (h : ChildEntry start auth l i k .miller s) : BlsMillerLoop.X86_64.Placed s s auth := by
  have pc : s.rip = millerBase start.rip := h.target
  refine ⟨fun j => ?_,fun j => ?_⟩
  · rw [miller_address pc,miller_bytes start s]
    exact h.placed.image (.miller j)
  · rw [miller_address pc,miller_bytes start s]
    exact h.placed.execute (.miller j)

theorem ChildEntry.loop_link (h : ChildEntry start auth l i k .miller s) (small : k ≤ 4) :
    BlsMillerLoop.Protected (BlsMillerLoop.X86_64.buffers s) (BlsMillerLoop.X86_64.stack s) ⟨s.regs.get .rsp,8⟩ ∧
    BlsMiller.Allows (CanRead auth) ⟨s.regs.get .rsp,8⟩ := by
  have a : MillerArgs l k s := h.args
  have eq : (⟨s.regs.get .rsp,8⟩ : Region) = (stack start).returnSlot := by rw [h.stack];rfl
  rw [a.buffers small,eq]
  refine ⟨⟨Stack.link_valid h.fits,?_⟩,(h.access.stack (Stack.link_in h.fits)).1⟩
  intro p hit slot
  have frame := h.access.frame
  have out : ¬l.scratch.Contains p :=
    fun w => frame.scratchStack p ⟨Stack.link_in h.fits p slot,w⟩
  have away : ¬(BlsMillerLoop.X86_64.stack s).full.Contains p := by
    rw [miller_stack,h.stack]
    exact fun w => Stack.child_link h.fits (by change 2776 ≤ 3624;decide) p ⟨w,slot⟩
  rcases hit with dst | tmp | child | ⟨j,hj,target⟩
  · exact out (frame.temp_in p dst)
  · exact out (frame.pool_in p tmp)
  · exact away child
  · have lt : j < 4 := lt_of_lt_of_le hj small
    exact out (frame.row_in lt p (BlsMillerLoop.target_inside (frame.row lt) target))

#print axioms ChildEntry.loop_fits
#print axioms ChildEntry.loop_inside
#print axioms ChildEntry.loop_access
#print axioms ChildEntry.loop_aligned
#print axioms ChildEntry.loop_child
#print axioms ChildEntry.loop_placed
#print axioms ChildEntry.loop_link

end Crypto.BlsPairingCheck.X86_64

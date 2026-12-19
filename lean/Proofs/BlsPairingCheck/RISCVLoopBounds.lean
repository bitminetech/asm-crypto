import Proofs.BlsPairingCheck.RISCVTravel
import Proofs.BlsPairingCheck.RISCVLoopPair

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.HMACSHA256 (stackRegion)

theorem ChildEntry.loop_fits (h : ChildEntry start sc l i k .miller s) : (BlsMillerLoop.RISCV64.stack s).fits :=
  h.space (by change 2896 ≤ 3840;decide)

theorem ChildEntry.loop_inside (h : ChildEntry start sc l i k .miller s) : Within (BlsMillerLoop.RISCV64.stack s).full (stack start).full := by
  rw [miller_stack,h.stack]
  exact Stack.child_in h.fits (by change 2896 ≤ 3840;decide)

theorem ChildEntry.loop_access (h : ChildEntry start sc l i k .miller s) (pos : 0 < k) (small : k ≤ 4) :
    BlsMillerLoop.Access (BlsMillerLoop.RISCV64.buffers s) (BlsMillerLoop.RISCV64.stack s).full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have a : MillerArgs l k s := h.args
  rw [a.buffers small]
  exact h.access.miller (Stack.valid h.loop_fits) h.loop_inside pos small

theorem ChildEntry.loop_aligned (h : ChildEntry start sc l i k .miller s) (small : k ≤ 4) :
    BlsMillerLoop.Aligned (BlsMillerLoop.RISCV64.buffers s) := by
  have a : MillerArgs l k s := h.args
  rw [a.buffers small]
  exact h.access.frame.loop_aligned k

theorem ChildEntry.loop_child (h : ChildEntry start sc l i k .miller s) :
    (BlsMillerLoop.RISCV64.stack s).child.toNat % 16 = 0 := by
  have aligned := h.aligned
  have fit := Stack.available h.fits
  change 3840 ≤ (stack start).child.toNat at fit
  change ((s.reg 2) - 112#64 - 0#64).toNat % 16 = _
  rw [h.stack,BitVec.sub_sub]
  rw [BitVec.toNat_sub_of_le (by change 112 ≤ (stack start).child.toNat;omega)]
  change ((stack start).child.toNat - 112) % 16 = _
  omega

theorem ChildEntry.loop_ram (h : ChildEntry start sc l i k .miller s) (ram : RAM l (stack start)) (small : k ≤ 4) :
    BlsMillerLoop.RISCV64.FieldRAM (BlsMillerLoop.RISCV64.buffers s) (BlsMillerLoop.RISCV64.stack s) := by
  have a : MillerArgs l k s := h.args
  rw [a.buffers small]
  refine ⟨ram.scratch.offset (k := 576) (by decide) (by decide),
    ram.scratch.offset (k := 3456) (by decide) (by decide),?_⟩
  rw [miller_stack,h.stack]
  exact ram.child (n := 2896) (by change 2896 ≤ 3840;decide) (by decide)

#print axioms ChildEntry.loop_fits
#print axioms ChildEntry.loop_inside
#print axioms ChildEntry.loop_access
#print axioms ChildEntry.loop_aligned
#print axioms ChildEntry.loop_child
#print axioms ChildEntry.loop_ram

end Crypto.BlsPairingCheck.RISCV64

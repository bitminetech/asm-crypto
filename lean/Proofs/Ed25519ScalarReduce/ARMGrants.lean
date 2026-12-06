import Proofs.Ed25519ScalarReduce.ARMInvocation
import Proofs.Ed25519ScalarReduce.ARMSetup
import Proofs.BlsG1Double.ARMResources

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState)

theorem Invocation.stack_access {base : Addr} (call : Invocation base) (off count : Nat)
    (bounds : off + count ≤ 224) :
    call.cpu.mem.canRead ((localsRegion call.cpu).base + BitVec.ofNat 64 off) count = true ∧
      call.cpu.mem.canWrite ((localsRegion call.cpu).base + BitVec.ofNat 64 off) count = true := by
  exact ⟨caller_region_read _ _ call.stack.valid call.stack.read off count bounds,
    caller_region_write _ _ call.stack.valid call.stackWrite off count bounds⟩

theorem Invocation.saved_slot {base : Addr} (call : Invocation base) (i : Fin 12) :
    call.cpu.mem.canWrite (call.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have address : call.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) =
      (localsRegion call.cpu).base + BitVec.ofNat 64 (128 + 8 * i.val) := by
    simp only [localsRegion, Crypto.HMACSHA256.stackRegion, BitVec.ofNat_add]
    bv_omega
  rw [address]
  exact (call.stack_access (128 + 8 * i.val) 8 (by have := i.isLt; omega)).2

theorem Invocation.capture_frame {base : Addr} (call : Invocation base) :
    runDecoded (callerEnter 128) call.cpu = reserveLocals (enteredState call.cpu 96) 128 := by
  have aligned := Crypto.BlsG1Double.ARM64.aligned_sub call.cpu.sp 96#64
    (beq_iff_eq.mp call.alignedStack) (by decide +kernel)
  exact enter_caller _ _ call.alignedStack aligned call.saved_slot

theorem slot_inside {base : Addr} (call : Invocation base) (off bytes : Nat)
    (fits : off + bytes ≤ 224) (address : Addr)
    (hit : (regionSlice (localsRegion call.cpu) off bytes).Contains address) :
    (localsRegion call.cpu).Contains address :=
  regionSlice_inside _ _ _ call.stack.valid fits address hit

theorem slots_separate {base : Addr} (call : Invocation base) (one other : Nat)
    (ordered : one + 32 ≤ other) (fits : other + 32 ≤ 224) :
    (regionSlice (localsRegion call.cpu) one 32).Disjoint
      (regionSlice (localsRegion call.cpu) other 32) :=
  regionSlices_disjoint _ _ _ _ _ call.stack.valid ordered fits

end Crypto.Ed25519.ScalarReduce.ARM64

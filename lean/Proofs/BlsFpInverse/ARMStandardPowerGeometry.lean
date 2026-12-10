import Proofs.BlsFpInverse.ARMStandardWrapper
import Proofs.BlsFpInverse.ARMStandardCalls
import Proofs.BlsFp2Mul.ScalarMemory

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  frame_base_end stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)

def childFrame (s : State) : Region := regionSlice (frame s) 0 944

theorem child_frame {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.fullStack (poweredEntry c.cpu) = childFrame c.cpu := by
  have sp := (power_entry c.cpu c.pc).stack
  unfold Crypto.BlsFpPow.ARM64.fullStack childFrame regionSlice frame
  rw [sp]
  congr 1
  unfold stackBytes
  bv_omega

theorem saved_valid {base : Address} (c : Invocation base) : (savedArea c.cpu).Valid :=
  (stack_subset c 944 96 (by decide)).1

theorem entry_grants {base : Address} (c : Invocation base) : EntryGrants c.cpu := by
  have stack : c.cpu.sp.toNat % 16 = 0 := by
    have ok : (c.cpu.sp &&& 15#64) = 0#64 := eq_of_beq c.alignedSP
    have mask := congrArg BitVec.toNat ok
    change c.cpu.sp.toNat &&& (2 ^ 4 - 1) = 0 at mask
    rw [Nat.and_two_pow_sub_one_eq_mod] at mask
    exact mask
  have avail : 96 ≤ c.cpu.sp.toNat := by have avail := c.stackAvailable; unfold stackBytes at avail; omega
  have alignment := stackRegion_aligned c.cpu.sp 96 stack (by decide) avail
  refine ⟨c.alignedSP, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    change (c.cpu.sp - 96#64).toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact alignment
  · intro i
    rw [← saved_base]
    have writable (p : Address) (hit : (savedArea c.cpu).Contains p) : c.cpu.mem.canWrite p 1 = true :=
      c.writeStack p ((stack_subset c 944 96 (by decide)).2 p hit)
    exact caller_region_write _ _ (saved_valid c) writable _ _ (by
      have hi := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega)

theorem power_entry_running {base : Address} (c : Invocation base) :
    (poweredEntry c.cpu).status = .Running :=
  (power_entry c.cpu c.pc).live.trans c.active

theorem power_entry_path {base : Address} (c : Invocation base) :
    ∃ trace, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu) := by
  have initial := entry_effect c.cpu (entry_grants c)
  have live : (runDecoded enter c.cpu).status = .Running := by
    rw [initial]
    exact c.active
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨initialTrace, _, front⟩ := entry_replay c.pc (c.loaded .inverse) (entry_grants c) c.active
  rw [initial] at front
  have atCall : (prepared c.cpu).pc = base + BitVec.ofNat 64 44 := by
    change c.cpu.pc + 44#64 = _
    rw [c.pc]
  have next := wrapper_step (.call _) atCall (by decide) call_checked
    (front.keeps_code (c.loaded .inverse)) (by rw [← initial]; exact live) (power_entry_running c)
  exact ⟨_, front.append next⟩

theorem frame_outside {base : Address} (c : Invocation base) (p : Address)
    (other : ¬(savedArea c.cpu).Contains p) :
    (poweredEntry c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(power_entry c.cpu c.pc).memory, frameMem]
  have away := caller_outside_delta (savedArea c.cpu) (saved_valid c) p other
  rw [saved_base] at away
  exact writeWords_outside _ _ _ _ _ away

theorem frame_read {base : Address} (c : Invocation base) (p : Address) {width : Nat}
    (read : c.cpu.mem.canRead p width = true) :
    (poweredEntry c.cpu).mem.canRead p width = true := by
  rw [(power_entry c.cpu c.pc).memory, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ read

theorem frame_write {base : Address} (c : Invocation base) (p : Address) (width : Nat) :
    (poweredEntry c.cpu).mem.canWrite p width = c.cpu.mem.canWrite p width := by
  rw [(power_entry c.cpu c.pc).memory, frameMem, writeWords_canWrite]

end Crypto.BlsFpInverse.ARM64.Standard

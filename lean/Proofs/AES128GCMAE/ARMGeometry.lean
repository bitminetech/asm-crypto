import Proofs.AES128GCMAE.ARMCaller
import Proofs.HMACSHA256.RegionSlice
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlice_subset regionSlices_disjoint frame_base_end stackRegion_slice stackRegion_aligned)

theorem workspace_address (s : State) : workspaceBase s = s.sp - 912#64 := by
  change s.sp - 96#64 - 816#64 = _
  bv_omega

theorem workspace_room {base : Addr} (call : Invocation base) : 624 ≤ (workspaceBase call.cpu).toNat := by
  rw [workspace_address]
  have space := frame_base_end call.cpu.sp 912 (by have := call.stackAvailable; omega)
  change (call.cpu.sp - 912#64).toNat + 912 = call.cpu.sp.toNat at space
  have := call.stackAvailable
  omega

theorem workspace_aligned {base : Addr} (call : Invocation base) : (workspaceBase call.cpu).toNat % 16 = 0 := by
  rw [workspace_address]
  exact stackRegion_aligned call.cpu.sp 912 call.stackAligned (by decide) (by have := call.stackAvailable; omega)

theorem workspace_slot (s : State) (off len : Nat) (fits : off ≤ 912) :
    (⟨workspaceBase s + BitVec.ofNat 64 off, len⟩ : Region) = regionSlice (callStack s) (624 + off) len := by
  rw [workspace_address, callStack, stackRegion_slice _ _ _ _ (by omega)]
  congr 1
  rw [show 1536 - (624 + off) = 912 - off by omega]
  have sum : BitVec.ofNat 64 (912 - off) + BitVec.ofNat 64 off = 912#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fits]
  rw [← sum]
  bv_omega

theorem workspace_child (s : State) (depth : Nat) (fits : depth ≤ 624) :
    stackRegion (workspaceBase s) depth = regionSlice (callStack s) (624 - depth) depth := by
  rw [workspace_address, callStack, stackRegion_slice _ _ _ _ (by omega)]
  unfold stackRegion
  congr 1
  rw [show 1536 - (624 - depth) = 912 + depth by omega, BitVec.ofNat_add, BitVec.sub_sub]

theorem slot_valid {base : Addr} (call : Invocation base) (off len : Nat) (fits : off + len ≤ 912) :
    (⟨workspaceBase call.cpu + BitVec.ofNat 64 off, len⟩ : Region).Valid := by
  rw [workspace_slot _ _ _ (by omega)]
  exact regionSlice_valid _ _ _ call.stackAccess.valid (by change 624 + off + len ≤ 1536; omega)

theorem slot_inside {base : Addr} (call : Invocation base) (off len : Nat) (fits : off + len ≤ 912) :
    ∀ p, (⟨workspaceBase call.cpu + BitVec.ofNat 64 off, len⟩ : Region).Contains p → (callStack call.cpu).Contains p := by
  rw [workspace_slot _ _ _ (by omega)]
  exact regionSlice_inside _ _ _ call.stackAccess.valid (by change 624 + off + len ≤ 1536; omega)

theorem child_inside {base : Addr} (call : Invocation base) (depth : Nat) (fits : depth ≤ 624) :
    ∀ p, (stackRegion (workspaceBase call.cpu) depth).Contains p → (callStack call.cpu).Contains p := by
  rw [workspace_child _ _ fits]
  exact regionSlice_inside _ _ _ call.stackAccess.valid (by change 624 - depth + depth ≤ 1536; omega)

theorem child_slot_disjoint {base : Addr} (call : Invocation base) (depth off len : Nat)
    (child : depth ≤ 624) (slot : off + len ≤ 912) :
    (stackRegion (workspaceBase call.cpu) depth).Disjoint
      (⟨workspaceBase call.cpu + BitVec.ofNat 64 off, len⟩ : Region) := by
  rw [workspace_child _ _ child, workspace_slot _ _ _ (by omega)]
  exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by omega)
    (by change 624 + off + len ≤ 1536; omega)

theorem slot_disjoint {base : Addr} (call : Invocation base) (a aLen b bLen : Nat)
    (ordered : a + aLen ≤ b) (fits : b + bLen ≤ 912) :
    (⟨workspaceBase call.cpu + BitVec.ofNat 64 a, aLen⟩ : Region).Disjoint
      (⟨workspaceBase call.cpu + BitVec.ofNat 64 b, bLen⟩ : Region) := by
  rw [workspace_slot _ _ _ (by omega), workspace_slot _ _ _ (by omega)]
  exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by omega)
    (by change 624 + b + bLen ≤ 1536; omega)

theorem slot_alignment {base : Addr} (call : Invocation base) (off : Nat) (fits : off ≤ 912)
    (aligned : off % 16 = 0) : (workspaceBase call.cpu + BitVec.ofNat 64 off).toNat % 16 = 0 := by
  have reserve : 912 - off ≤ call.cpu.sp.toNat := by have := call.stackAvailable; omega
  have remaining : (912 - off) % 16 = 0 := by omega
  have slot := congrArg Region.base (workspace_slot call.cpu off 0 fits)
  rw [callStack, stackRegion_slice _ _ _ _ (by omega), show 1536 - (624 + off) = 912 - off by omega] at slot
  change workspaceBase call.cpu + BitVec.ofNat 64 off = call.cpu.sp - BitVec.ofNat 64 (912 - off) at slot
  rw [slot]
  exact stackRegion_aligned call.cpu.sp (912 - off) call.stackAligned remaining reserve

private theorem readable_after {op : Instr} (allowed : Crypto.ARM64.Linked.Operation op)
    (s : State) (p : Addr) (n : Nat) (grant : s.mem.canRead p n = true) :
    (Crypto.ChaCha20.ARM64.execute op s).mem.canRead p n = true := by
  cases allowed with
  | localStep selected => exact Crypto.Poly1305.ARM64.local_keeps_read op selected s p n grant
  | call => exact grant
  | pure effect => rwa [effect.keepsMemory]

theorem replay_keeps_read {base : Addr} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events out) (p : Addr) (n : Nat) (grant : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  induction run with
  | nil => exact grant
  | step form _ _ _ _ ih => exact ih (readable_after form _ p n grant)

theorem read_of_run {base : Addr} (call : Invocation base) {s : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu events s) {p : Addr}
    (grant : call.cpu.mem.canRead p 1 = true) : s.mem.canRead p 1 = true := by
  exact replay_keeps_read run p 1 grant

theorem write_of_run {base : Addr} (call : Invocation base) {s : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu events s) {p : Addr}
    (grant : call.cpu.mem.canWrite p 1 = true) : s.mem.canWrite p 1 = true := by
  simpa only [Memory.canWrite, Memory.allPerm, run.keeps_permissions] using grant

/-- Callee work and wrapper locals below the wrapper's saved registers. -/
def workingStack (s : State) : Region := regionSlice (callStack s) 0 1440

theorem working_inside_stack {base : Addr} (call : Invocation base) (p : Addr)
    (hit : (workingStack call.cpu).Contains p) : (callStack call.cpu).Contains p :=
  regionSlice_inside _ _ _ call.stackAccess.valid (by change 1440 ≤ 1536; decide) p hit

theorem working_slot_inside {base : Addr} (call : Invocation base) (off len : Nat) (fits : off + len ≤ 816)
    (p : Addr) (hit : (⟨workspaceBase call.cpu + BitVec.ofNat 64 off, len⟩ : Region).Contains p) :
    (workingStack call.cpu).Contains p := by
  rw [workspace_slot _ _ _ (by omega)] at hit
  apply regionSlice_subset _ _ _ _ _ call.stackAccess.valid _ _ _ p hit
  · omega
  · omega
  · change 1440 ≤ 1536; decide

theorem working_child_inside {base : Addr} (call : Invocation base) (depth : Nat) (fits : depth ≤ 624)
    (p : Addr) (hit : (stackRegion (workspaceBase call.cpu) depth).Contains p) :
    (workingStack call.cpu).Contains p := by
  rw [workspace_child _ _ fits] at hit
  apply regionSlice_subset _ _ _ _ _ call.stackAccess.valid _ _ _ p hit
  · omega
  · omega
  · change 1440 ≤ 1536; decide

theorem saved_disjoint_working {base : Addr} (call : Invocation base) :
    (workingStack call.cpu).Disjoint (stackRegion call.cpu.sp 96) := by
  have saved : stackRegion call.cpu.sp 96 = regionSlice (callStack call.cpu) 1440 96 := by
    rw [callStack, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  rw [saved]
  exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide) (by change 1536 ≤ 1536; decide)

end Crypto.AES128GCMAE.ARM64

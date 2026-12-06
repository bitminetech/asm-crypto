import Proofs.AES128GCMAD.ARMCalls
import Proofs.AES128GCMAE.ARMGeometry

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.AES128GCMAE.ARM64 (Addr callStack workspaceBase workspace_address workspace_slot workspace_child workingStack)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside regionSlice_valid regionSlice_subset regionSlices_disjoint
  frame_base_end stackRegion_aligned)

theorem workspace_room {base : Addr} (call : Invocation base) : 624 ≤ (workspaceBase call.cpu).toNat := by
  rw [workspace_address]
  have space := frame_base_end call.cpu.sp 912 (by have := call.stackAvailable; omega)
  change (call.cpu.sp - 912#64).toNat + 912 = call.cpu.sp.toNat at space
  have := call.stackAvailable
  omega

theorem workspace_aligned {base : Addr} (call : Invocation base) : (workspaceBase call.cpu).toNat % 16 = 0 := by
  rw [workspace_address]
  exact stackRegion_aligned call.cpu.sp 912 call.stackAligned (by decide) (by have := call.stackAvailable; omega)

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

theorem working_inside_stack {base : Addr} (call : Invocation base) (p : Addr)
    (inside : (workingStack call.cpu).Contains p) : (callStack call.cpu).Contains p :=
  regionSlice_inside _ _ _ call.stackAccess.valid (by change 1440 ≤ 1536; decide) p inside

theorem working_slot_inside {base : Addr} (call : Invocation base) (off len : Nat) (fits : off + len ≤ 816)
    (p : Addr) (inside : (⟨workspaceBase call.cpu + BitVec.ofNat 64 off, len⟩ : Region).Contains p) :
    (workingStack call.cpu).Contains p := by
  rw [workspace_slot _ _ _ (by omega)] at inside
  apply regionSlice_subset _ _ _ _ _ call.stackAccess.valid _ _ _ p inside
  · omega
  · omega
  · change 1440 ≤ 1536; decide

theorem working_child_inside {base : Addr} (call : Invocation base) (depth : Nat) (fits : depth ≤ 624)
    (p : Addr) (inside : (stackRegion (workspaceBase call.cpu) depth).Contains p) : (workingStack call.cpu).Contains p := by
  rw [workspace_child _ _ fits] at inside
  apply regionSlice_subset _ _ _ _ _ call.stackAccess.valid _ _ _ p inside
  · omega
  · omega
  · change 1440 ≤ 1536; decide

theorem replay_keeps_read {base : Addr} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events out) (p : Addr) (n : Nat) (grant : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  induction run with
  | nil => exact grant
  | step form _ _ _ _ ih =>
    apply ih
    cases form with
    | localStep selected => exact Crypto.Poly1305.ARM64.local_keeps_read _ selected _ p n grant
    | call => exact grant
    | pure effect => rwa [effect.keepsMemory]

theorem read_of_run {base : Addr} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) {p : Addr} (grant : s.mem.canRead p 1 = true) :
    t.mem.canRead p 1 = true :=
  replay_keeps_read run p 1 grant

theorem write_of_run {base : Addr} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) {p : Addr} (grant : s.mem.canWrite p 1 = true) :
    t.mem.canWrite p 1 = true := by
  simpa only [Memory.canWrite, Memory.allPerm, run.keeps_permissions] using grant

end Crypto.AES128GCMAD.ARM64

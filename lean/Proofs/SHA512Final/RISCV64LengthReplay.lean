import Proofs.SHA512Final.RISCV64LengthPrelude
import Proofs.SHA512Blocks.RISCV64OrdinaryLengthReverse

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.SHA512Block.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase BorrowedSailTrace forwardEven
  segmentFromLoadedText borrowedSegment_observed observePolyCode)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512OneShot.RISCV64 (LengthPlacement writeEncodedLength writeLength_sailTracePublic
  lengthSetup_effect runLengthStores_effect)
open Crypto.SHA512Blocks.RISCV64.Caller (OrdinaryLengthStoreMemory ordinaryLengthStores_fromMemory
  OrdinaryLengthReverseMemory ordinaryLengthReverse_fromMemory)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.Keccak256 (byteLength)

private def stores (s : CPU) (input : Input) := Crypto.SHA512OneShot.RISCV64.lengthStart (lengthReady s input)
private def stored (s : CPU) (input : Input) := runLengthStores (stores s input) 8
private def reverseSite (s : CPU) (input : Input) := Crypto.SHA512OneShot.RISCV64.reverseStart (lengthReady s input)

private theorem length_read (s : CPU) :
    Crypto.SHA512OneShot.RISCV64.LengthSetup s (Crypto.SHA512OneShot.RISCV64.lengthStart s)
      (s.mem.read64 (s.reg 8#5 + 64#64)) :=
  lengthSetup_effect s _ rfl

private theorem lengthBuffer {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    (stores s input).reg 28#5 = s.reg 10#5 + 184#64 := by
  have step := length_read (lengthReady s input)
  rw [show (stores s input).reg 28#5 = _ from step.pointer, (length_geometry entry scope permissions).buffer,
    BitVec.add_assoc]
  rfl

private theorem byte_position (s : CPU) (j : Nat) :
    s.reg 10#5 + 184#64 + BitVec.ofNat 64 j = (context s).base + BitVec.ofNat 64 (184 + j) := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 184 = 184#64 from rfl, ← BitVec.ofNat_add]
  rfl

private theorem regionSlot {base s input} (entry : BorrowEntry base s input) (j : Nat) (fit : j < 16) :
    (context s).Contains (s.reg 10#5 + 184#64 + BitVec.ofNat 64 j) := by
  rw [byte_position]
  exact caller_region_contains_offset _ entry.contextValid _ (by change 184 + j < 200; omega)

set_option maxRecDepth 8192 in
theorem stores_memory {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    OrdinaryLengthStoreMemory base (stores s input) := by
  let head := stores s input
  have k := length_read (lengthReady s input)
  have buf := lengthBuffer entry scope permissions
  have pc : head.pc = base + 144#64 := by
    rw [show head.pc = _ from k.cursor, (length_geometry entry scope permissions).pc, BitVec.add_assoc]
    rfl
  obtain ⟨_, path⟩ := length_setup_replays entry scope permissions
  have text := (Classical.choice entry.text).native path
  refine ⟨text, pc, pc.symm ▸ forwardEven base 144 entry.aligned (by decide), k.index, ?_, ?_, ?_⟩
  · rw [buf]
    exact entry.stateRAM.offset (k := 184) (size := 16) (by decide) (by decide)
  · intro j fit
    rw [buf]
    exact path.keepsRead _ _ (entry.stateRead _ (regionSlot entry j fit))
  · intro j fit
    rw [buf]
    change head.mem.allPerm (fun p => p.w && !p.x) _ _ = true
    exact (allPerm_eq_of_perm path.permissions _ _ _).trans (entry.stateWrite _ (regionSlot entry j fit))

set_option maxRecDepth 8192 in
theorem stores_replay {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (stored s input) := by
  obtain ⟨_, prior⟩ := length_setup_replays entry scope permissions
  have grants := permissions.preserved prior.permissions
  let place := ordinaryLengthStores_fromMemory (stores_memory entry scope permissions)
  obtain ⟨_, ran, _, _, _⟩ := seedLengthStores_sailTracePublic_count place place grants grants ⟨rfl, fun _ _ => rfl⟩ 8 (by decide)
  exact ⟨_, prior.append ran⟩

private theorem stored_pc {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    (stored s input).pc = base + 168#64 := by
  have ready := stores_memory entry scope permissions
  have words := runLengthStores_effect (stores s input) ready.index 8 (by decide)
  rw [show (stored s input).pc = _ from words.pc, ready.pc]
  simp only [lt_self_iff_false, if_false, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
noncomputable def reverse_setup {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    SegmentAccess lengthReverseSetupImage lengthReverseSetup (stored s input) (reverseSite s input) := by
  obtain ⟨_, path⟩ := stores_replay entry scope permissions
  let code := (Classical.choice entry.text).native path
  have pc := stored_pc entry scope permissions
  have even : (stored s input).pc.toNat % 2 = 0 := pc.symm ▸ forwardEven base 168 entry.aligned (by decide)
  have split : final.take 57 ++ lengthReverseSetupImage ++ final.drop 59 = final := by decide +kernel
  exact segmentFromLoadedText base (final.take 57) lengthReverseSetupImage (final.drop 59)
    lengthReverseSetup pc even (by rw [split]; exact code.loaded) (byteLength final + 2) code.ram code.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem reverse_setup_replays {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (reverseSite s input) := by
  obtain ⟨events, prior⟩ := stores_replay entry scope permissions
  let u := stored s input
  have grants : ScopedPermissions scope u.mem := permissions.preserved prior.permissions
  let segment : SegmentAccess lengthReverseSetupImage lengthReverseSetup u (execute lengthReverseSetup u) :=
    reverse_setup entry scope permissions
  have done : BorrowedSailTrace scope.protected u (observePolyCode lengthReverseSetup u) (execute lengthReverseSetup u) :=
    borrowedSegment_observed segment (by decide +kernel) (by decide +kernel) lengthReverseSetup_decode grants
  exact ⟨events ++ _, prior.append done⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem reverse_memory {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    OrdinaryLengthReverseMemory base (reverseSite s input) := by
  let u := stored s input
  let t := reverseSite s input
  have k := length_read (lengthReady s input)
  have words := runLengthStores_effect (stores s input) k.index 8 (by decide)
  have controls := reverseSetup_view u
  have pc : t.pc = base + 174#64 := by
    rw [show t.pc = _ from controls.2.2.2.1, stored_pc entry scope permissions, BitVec.add_assoc]
    rfl
  have atBuffer : t.reg 28#5 = s.reg 10#5 + 184#64 := by
    rw [show t.reg 28#5 = _ from controls.2.1, show u.reg 18#5 = _ from words.buffer,
      show (stores s input).reg 18#5 = _ from k.buffer, (length_geometry entry scope permissions).buffer, BitVec.add_assoc]
    rfl
  obtain ⟨_, path⟩ := reverse_setup_replays entry scope permissions
  have text := (Classical.choice entry.text).native path
  refine ⟨text, pc, pc.symm ▸ forwardEven base 174 entry.aligned (by decide), controls.1, ?_, ?_, ?_⟩
  · rw [atBuffer]
    exact entry.stateRAM.offset (k := 184) (size := 16) (by decide) (by decide)
  · intro j fit
    rw [atBuffer]
    exact path.keepsRead _ _ (entry.stateRead _ (regionSlot entry j fit))
  · intro j fit
    rw [atBuffer]
    change t.mem.allPerm (fun p => p.w && !p.x) _ _ = true
    rw [allPerm_eq_of_perm path.permissions]
    exact entry.stateWrite _ (regionSlot entry j fit)

noncomputable def length_placement {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) : LengthPlacement (lengthReady s input) :=
  ⟨length_setup entry scope permissions, ordinaryLengthStores_fromMemory (stores_memory entry scope permissions),
    reverse_setup entry scope permissions, ordinaryLengthReverse_fromMemory (reverse_memory entry scope permissions)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem length_written {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (writeEncodedLength (lengthReady s input)) := by
  obtain ⟨_, before⟩ := length_replays entry scope permissions
  have grants := permissions.preserved before.permissions
  let native := length_placement entry scope permissions
  obtain ⟨_, wrote, _, _, _⟩ := writeLength_sailTracePublic native native grants grants ⟨rfl, fun _ _ => rfl⟩ _ _ rfl rfl
  exact ⟨_, before.append wrote⟩

end Crypto.SHA512Final.RISCV64

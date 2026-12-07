import Proofs.SHA512Final.RISCV64Digest
import Proofs.SHA512Blocks.RISCV64OrdinaryFinalReturn

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase forwardEven segmentFromLoadedText borrowedSegment_observed)
open Crypto.Baseline (BorrowScope)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.Keccak256 (byteLength)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final

def statusSite (s : CPU) (input : Input) := execute seedFinalizeStatus (emitted (lengthReady s input))
def done (s : CPU) (input : Input) := execute (callerLeave 0) (statusSite s input)

set_option maxRecDepth 8192 in
theorem emitted_geometry {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    (emitted (lengthReady s input)).pc = base + 284#64 ∧
    (emitted (lengthReady s input)).reg 2#5 = s.reg 2#5 - 112#64 := by
  have geo := digest_geometry entry.toBorrowEntry scope permissions
  have mem := digest_memory entry scope permissions
  have effect := emitDigest_effect _ geo.index mem.disjoint 8 (by decide)
  refine ⟨?_, effect.stack.trans geo.stack⟩
  change (emitDigest (lastDigest (lengthReady s input)) 8).pc = _
  rw [effect.pc, geo.pc, if_neg (by decide : ¬ (8 : Nat) < 8), BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
noncomputable def status_placement {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    SegmentAccess seedFinalizeStatusImage seedFinalizeStatus (emitted (lengthReady s input)) (statusSite s input) := by
  obtain ⟨_, trace⟩ := digest_emitted_replays entry scope permissions
  have text := (Classical.choice entry.text).native trace
  have pc := (emitted_geometry entry scope permissions).1
  have even := pc.symm ▸ forwardEven base 284 entry.aligned (by decide)
  have split : image.take 94 ++ seedFinalizeStatusImage ++ image.drop 95 = image := by decide +kernel
  exact segmentFromLoadedText base (image.take 94) seedFinalizeStatusImage (image.drop 95)
    seedFinalizeStatus pc even (by rw [split]; exact text.loaded) (byteLength image + 2) text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

set_option maxRecDepth 16384 in
theorem status_replays {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (statusSite s input) := by
  obtain ⟨_, prior⟩ := digest_emitted_replays entry scope permissions
  have status := borrowedSegment_observed (status_placement entry scope permissions) (by decide +kernel) (by decide +kernel)
    seedFinalizeStatus_decode (permissions.preserved prior.permissions)
  exact ⟨_, prior.append status⟩

private theorem frame_at (s : CPU) :
    s.reg 2#5 - 112#64 = (stackRegion s).base + 752#64 := by
  change s.reg 2#5 - 112#64 = s.reg 2#5 - 864#64 + 752#64
  bv_omega

set_option maxRecDepth 8192 in
theorem return_memory {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    OrdinaryFinalReturnMemory base (statusSite s input) := by
  have body := emitted_geometry entry scope permissions
  have status := seedFinalizeStatus_effect (emitted (lengthReady s input))
  have pc : (statusSite s input).pc = base + 286#64 := by
    rw [show (statusSite s input).pc = _ from status.2.2.2, body.1, BitVec.add_assoc]
    rfl
  have stack : (statusSite s input).reg 2#5 = (stackRegion s).base + 752#64 :=
    status.2.1.trans (body.2.trans (frame_at s))
  obtain ⟨_, trace⟩ := status_replays entry scope permissions
  have code := (Classical.choice entry.text).native trace
  have aligned : (stackRegion s).base.toNat % 8 = 0 := by
    change (s.reg 2#5 - 864#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    have given := entry.stackAligned
    change (2^64 - 864 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  refine ⟨code, pc, pc.symm ▸ forwardEven base 286 entry.aligned (by decide), ?_, ?_, ?_⟩
  · rw [stack]
    exact aligned_add _ _ aligned (by decide)
  · rw [stack]
    exact entry.fullStackRAM.offset (k := 752) (size := 104) (by decide) (by decide)
  · intro j fit
    rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add]
    exact trace.keepsRead _ 1 (entry.stackRead _ (caller_region_contains_offset _ entry.stackValid _
      (by change 752 + j < 864; omega)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem final_replays {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (done s input) := by
  obtain ⟨_, prior⟩ := status_replays entry scope permissions
  have last := borrowedSegment_observed (ordinaryFinalReturn_fromMemory (return_memory entry scope permissions))
    seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode
    (permissions.preserved prior.permissions)
  exact ⟨_, prior.append last⟩

end Crypto.SHA512Final.RISCV64

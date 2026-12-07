import Proofs.SHA512Final.RISCV64LastBlock
import Proofs.SHA512Blocks.RISCV64OrdinaryDigestAdmission

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Baseline (BorrowScope Region)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (execute aligned_add execute_keeps_register)
open Crypto.Keccak256 (byteLength logical_read_one logical_write_one)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (writeEncodedLength writeEncodedLength_result)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase BorrowedSailTrace segmentFromLoadedText
  forwardEven borrowedSegment_observed shaReadFromBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

def digest (s : CPU) : Region := ⟨s.reg 11#5, 64⟩

structure DigestEntry (base : Addr) (s : CPU) (input : Input) : Prop extends BorrowEntry base s input where
  digestValid : (digest s).Valid
  digestContext : (digest s).Disjoint (context s)
  digestStack : (digest s).Disjoint (stackRegion s)
  digestImage : (digest s).Disjoint (imageRegion base)
  digestRAM : Crypto.RISCV64.SailPort.RAMWindow (s.reg 11#5) 64
  digestWrite : ∀ p, (digest s).Contains p → s.mem.canWrite p 1 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
noncomputable def digest_reset {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    SegmentAccess resetIndexImage resetIndexCode (lastReturned (lengthReady s input)) (lastDigest (lengthReady s input)) := by
  obtain ⟨_, trace⟩ := last_return_replays entry scope permissions
  have text := (Classical.choice entry.text).native trace
  have pc := last_return_pc entry scope permissions
  have even := pc.symm ▸ forwardEven base 240 entry.aligned (by decide)
  have split : image.take 80 ++ resetIndexImage ++ image.drop 81 = image := by decide +kernel
  exact segmentFromLoadedText base (image.take 80) resetIndexImage (image.drop 81)
    resetIndexCode pc even (by rw [split]; exact text.loaded) imageBytes text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem digest_start_replays {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (lastDigest (lengthReady s input)) := by
  obtain ⟨_, prior⟩ := last_return_replays entry scope permissions
  have done := borrowedSegment_observed (digest_reset entry scope permissions) resetIndexCheck.1 resetIndexCheck.2
    resetIndexBound (permissions.preserved prior.permissions)
  exact ⟨_, prior.append done⟩

private theorem resetDigestView (s : CPU) :
    let out := execute resetIndexCode s
    out.pc = s.pc + 2#64 ∧ out.reg 5#5 = 0#64 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [resetIndexCode, execute, Crypto.SHA512Block.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem digestCore_keeps {reg : Crypto.RISCV64.Reg}
    (first : passBuffersCode.all (fun op => !(op.target == some reg)) = true)
    (last : shortCallCode.all (fun op => !(op.target == some reg)) = true)
    (s : CPU) : (lastEntry s).reg reg = (sealedLength s).reg reg :=
  (execute_keeps_register shortCallCode (lastBuffers s) reg last).trans
    (execute_keeps_register passBuffersCode (sealedLength s) reg first)

structure DigestGeometry (base : Addr) (s : CPU) (input : Input) : Prop where
  pc : (lastDigest (lengthReady s input)).pc = base + 242#64
  index : (lastDigest (lengthReady s input)).reg 5#5 = 0#64
  hash : (lastDigest (lengthReady s input)).reg 8#5 = s.reg 10#5
  output : (lastDigest (lengthReady s input)).reg 9#5 = s.reg 11#5
  stack : (lastDigest (lengthReady s input)).reg 2#5 = s.reg 2#5 - 112#64

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2600000 in
theorem digest_geometry {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) : DigestGeometry base s input := by
  let ready := lengthReady s input
  have geo := length_geometry entry scope permissions
  have compressor := (last_borrow entry scope permissions).abi
  have shape := resetDigestView (lastReturned ready)
  have sealed : sealedLength ready = writeEncodedLength ready := by
    unfold sealedLength endianStart encodeDone encodeStart writeEncodedLength
      Crypto.SHA512OneShot.RISCV64.reverseStart Crypto.SHA512OneShot.RISCV64.lengthStart
    rw [← lengthSetupCore_effect]
  have wrote := writeEncodedLength_result ready _ rfl
  refine ⟨?_, shape.2.1, ?_, ?_, ?_⟩
  · rw [show (lastDigest ready).pc = _ from shape.1, last_return_pc entry scope permissions]
    simp only [BitVec.add_assoc]
    rfl
  · have ctx := shape.2.2.1.trans ((compressor.saved 1).trans
      ((digestCore_keeps (reg := 8#5) (by decide +kernel) (by decide +kernel) ready).trans
        ((congrArg (fun u : CPU => u.reg 8#5) sealed).trans
          ((wrote.regs _ (.inl rfl)).trans geo.context))))
    exact ctx
  · exact shape.2.2.2.1.trans ((compressor.saved 2).trans
      ((digestCore_keeps (reg := 9#5) (by decide +kernel) (by decide +kernel) ready).trans
        ((congrArg (fun u : CPU => u.reg 9#5) sealed).trans
          ((wrote.regs _ (.inr (.inl rfl))).trans geo.output))))
  · exact shape.2.2.2.2.trans (compressor.stack.trans (last_dispatch entry scope permissions).site.stack)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem digest_memory {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    OrdinaryDigestMemory base (lastDigest (lengthReady s input)) := by
  let out := lastDigest (lengthReady s input)
  have geometry := digest_geometry entry.toBorrowEntry scope permissions
  obtain ⟨_, path⟩ := digest_start_replays entry.toBorrowEntry scope permissions
  have text := (Classical.choice entry.text).native path
  refine ⟨text, geometry.pc, geometry.pc.symm ▸ forwardEven base 242 entry.aligned (by decide),
    geometry.index, ?_, ?_, geometry.output.symm ▸ entry.digestRAM, ?_, ?_, ?_⟩
  · intro i j
    unfold hashSlot
    rw [geometry.hash, geometry.output, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset (context s) entry.contextValid (8 * i.val + j.val)
      (by change 8 * i.val + j.val < 200; omega)
    exact caller_outside_delta _ entry.digestValid _ (fun out => entry.digestContext _ ⟨out, hit⟩)
  · rw [geometry.hash]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      entry.stateRAM.offset (k := 0) (size := 64) (by decide) (by decide)
  · rw [geometry.hash]
    exact entry.contextAligned
  · intro i hi
    rw [geometry.hash]
    apply path.keepsRead _ 8
    apply shaReadFromBytes
    intro j hj
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.stateRead _ (caller_region_contains_offset _ entry.contextValid _ (by change 8 * i + j < 200; omega))
  · intro i hi
    rw [geometry.output]
    change out.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    exact (allPerm_eq_of_perm path.permissions _ _ _).trans
      (entry.digestWrite _ (caller_region_contains_offset _ entry.digestValid i hi))

theorem digest_emitted_replays {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (emitted (lengthReady s input)) := by
  obtain ⟨_, prior⟩ := digest_start_replays entry.toBorrowEntry scope permissions
  let placement := (ordinaryDigest_fromMemory (digest_memory entry scope permissions)).1
  obtain ⟨_, suffix⟩ := BorrowedPhase.fromSeed (digest_borrowed _ placement)
    (permissions.preserved prior.permissions)
  exact ⟨_, prior.append suffix⟩

end Crypto.SHA512Final.RISCV64

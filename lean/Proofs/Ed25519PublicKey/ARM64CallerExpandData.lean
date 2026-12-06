import Proofs.Ed25519PublicKey.ARM64CallerMulResult
import Proofs.SHA512Block.ARM64SeedWrapperBuffer

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded canRead_write8 allPerm_write8)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.SHA512Block.ARM64 (SeedWrapperSource seedWrapperData_fromSource)
open Crypto.Reference.SHA512Block (Word)

private def keepDestination (r : Nat) := r == 19

private theorem headerDestination (s : Arm64.State) :
    (runDecoded expandDescriptorHeader s).readReg64 .x19 = s.readReg64 .x0 := by
  let copy : List Arm64.Instr := [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0]
  let rest := expandDescriptorHeader.drop 1
  have shape : expandDescriptorHeader = copy ++ rest := rfl
  have move (cpu : Arm64.State) : (runDecoded copy cpu).readReg64 .x19 = cpu.readReg64 .x0 := by
    simp (config := {decide := true}) [copy, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  have keep := (decoded_register_frame keepDestination rest (runDecoded copy s) (by decide +kernel)).regs 19 (by decide)
  rw [shape, run_append]
  exact keep.trans (move s)

private theorem hashCall_destination (s : Arm64.State) :
    let entry := runDecoded expandHashArgs s
    entry.readReg64 .x1 = s.readReg64 .x19 ∧ entry.readReg64 .x19 = s.readReg64 .x19 := by
  simp (config := {decide := true}) [expandHashArgs, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
theorem expandSHAEntry_destination (windows : Bool) (s : Arm64.State) :
    (expandSHAEntry windows s).readReg64 .x1 = s.readReg64 .x0 ∧
      (expandSHAEntry windows s).readReg64 .x19 = s.readReg64 .x0 := by
  have kept : (expandSaved s).readReg64 .x0 = s.readReg64 .x0 :=
    (decoded_register_frame (· == 0) expandSave s (by decide +kernel)).regs 0 (by decide)
  have header := (headerDestination (expandSaved s)).trans kept
  have payload : (expandPayload s).readReg64 .x19 = (expandHeader s).readReg64 .x19 :=
    (decoded_register_frame keepDestination expandDescriptorPayload (expandHeader s) (by decide +kernel)).regs 19 (by decide)
  have called := hashCall_destination (expandPayload s)
  have link (t : Arm64.State) :
      (runDecoded [expandCall windows] t).readReg64 .x1 = t.readReg64 .x1 ∧
        (runDecoded [expandCall windows] t).readReg64 .x19 = t.readReg64 .x19 := by
    cases windows <;> exact ⟨rfl,rfl⟩
  have branch := link (expandCallSite s)
  exact ⟨branch.1.trans (called.1.trans (payload.trans header)),
    branch.2.trans (called.2.trans (payload.trans header))⟩

set_option maxRecDepth 8192 in
theorem expandDigest_destination {windows base s} (native : ExpandExecution windows base s) :
    clampOutput (expandDigest windows s) = s.readReg64 .x0 :=
  (native.hash.abi.registers ⟨2, by decide⟩).trans (expandSHAEntry_destination windows s).2

private theorem clampWrite_grant (m : Arm64.Memory) (target address : Word) (value : BitVec 8)
    (original : m.canWrite address 1 = true) : (m.write8 target value).canWrite address 1 = true := by
  unfold Arm64.Memory.canWrite at original ⊢
  rw [allPerm_write8]
  exact original

theorem clampFromInitial (s : Arm64.State)
    (lo : ClampGrant s 0#64) (hi : ClampGrant s 31#64) : ClampAccess s := by
  have lower := clampLow_effect s lo
  refine ⟨lo, ⟨?_, ?_⟩⟩
  · rw [lower.target, lower.memory]
    exact canRead_write8 _ _ _ _ _ hi.read
  · rw [lower.target, lower.memory]
    exact clampWrite_grant _ _ _ _ hi.write

attribute [local irreducible] publicKeyExpandEntry expandDigest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_expandData {windows base s seed} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (hash : SeedWrapperSource (expandSHAEntry windows (publicKeyExpandEntry s)) seed) :
    ExpandData windows (publicKeyExpandEntry s) seed := by
  let entry := publicKeyExpandEntry s
  let digest := expandDigest windows entry
  have avail : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s avail read stable write i
  have target : entry.readReg64 .x0 = s.sp - 288#64 :=
    (publicKeyExpand_arguments s).2.1.trans (publicKeySaved_effect s aligned frameAligned (fun i => (grants i).2)).1
  have serial := publicKey_replays windows base s path
  have dst : clampOutput digest = entry.readReg64 .x0 := expandDigest_destination serial.expand
  have stackStart : (stackAllocation (armProfile windows) s.sp).base = s.sp - 1504#64 := by cases windows <;> rfl
  have location := (dst.trans target).trans (inStack s.sp 288 1216 (by decide))
  obtain ⟨events, trace⟩ : LinkedPath s digest := serial.linkedExpandEntry.trans serial.expand.linkedDigest
  have grantsAt (off : Nat) (fits : off < 32) : ClampGrant digest (BitVec.ofNat 64 off) := by
    have allowed := publicKey_stackGrants windows s avail read stable write (1216 + off) 1 (by omega)
    have address : clampOutput digest + BitVec.ofNat 64 off =
        s.sp - 1504#64 + 1216#64 + BitVec.ofNat 64 off := congrArg (· + BitVec.ofNat 64 off) location
    have sourceRead := trace.keepsReadable _ 1 allowed.1
    have sourceWrite := trace.keepsWritable _ 1 allowed.2
    rw [stackStart, BitVec.ofNat_add, ← BitVec.add_assoc] at sourceRead sourceWrite
    refine ⟨?_, ?_⟩ <;> rw [address]
    · exact sourceRead
    · exact sourceWrite
  exact ⟨seedWrapperData_fromSource path.expand.wrapper hash, clampFromInitial digest (grantsAt 0 (by decide)) (grantsAt 31 (by decide)),
    (expandSHAEntry_destination windows entry).1, dst⟩

end Crypto.Ed25519.PublicKey.ARM64

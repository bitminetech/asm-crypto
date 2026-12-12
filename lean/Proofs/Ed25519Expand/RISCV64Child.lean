import Proofs.Ed25519Expand.RISCV64Entry
import Proofs.Ed25519Expand.RISCV64SHAImage

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace PhysicalGrants ReboundSeedCall reboundSeed_fromSailPrefix forwardEven)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice stackRegion_aligned regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (machineAuthority byteLength)
open Crypto.Poly1305.RISCV64 (caller_enter_execution PublicFlow)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Blocks.RISCV64.Caller (callMemory logicalState CallerEntry LinkedImage instructionSections)
open Crypto.SHA512Blocks.RISCV64.Caller.Seed (descriptor)

abbrev Invocation.child {base} (c : Invocation base) := reboundHashEntry c.view
abbrev Invocation.childMemory {base} (c : Invocation base) := callMemory (shaBase base) c.child 56

theorem Invocation.childControl {base} (c : Invocation base) :
    c.child.pc = shaBase base ∧ c.child.reg 2#5 = c.view.reg 2#5 - 176#64 ∧
    c.child.reg 10#5 = c.child.reg 2#5 ∧ c.child.reg 11#5 = c.view.reg 11#5 ∧
    c.child.reg 8#5 = c.child.reg 11#5 ∧ c.child.reg 1#5 = base + 78#64 := by
  have info := expandHashEntry_effect (expandSave c.view) c.seed c.encoding
  have savedPC : (expandSave c.view).pc = base + 28#64 :=
    (caller_enter_execution c.view 64).2.1.trans (congrArg (· + 28#64) c.pc)
  have savedOut : (expandSave c.view).reg 11#5 = c.view.reg 11#5 := by
    unfold expandSave CPU.reg
    rw [(caller_enter_execution c.view 64).1]
    simp (config := {decide := true}) [CPU.reg, CPU.put]
  have input : c.child.reg 10#5 = c.child.reg 2#5 :=
    (show c.child.reg 10#5 = _ from info.descriptor).trans info.stack.symm
  refine ⟨?_, info.stack.trans c.saveStack, input, info.dest.trans savedOut,
    info.savedDst.trans info.dest.symm, ?_⟩
  · change c.child.pc = base - 3920#64
    rw [show c.child.pc = _ from info.target, savedPC]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [show c.child.reg 1#5 = _ from info.link, savedPC, BitVec.add_assoc]
    rfl

theorem Invocation.childRegions {base} (c : Invocation base) :
    c.childMemory.input = regionSlice c.memory.frame 1184 56 ∧
    c.childMemory.digest = c.memory.output ∧
    c.childMemory.frame = regionSlice c.memory.frame 0 1184 ∧ c.childMemory.image = c.memory.sha := by
  have data := c.childControl
  refine ⟨?_, ?_, ?_, rfl⟩
  · change (⟨c.child.reg 10#5, 56⟩ : Region) = regionSlice (stackRegion (c.view.reg 2#5) 1360) 1184 56
    rw [data.2.2.1, data.2.1, stackRegion_slice _ _ _ _ (by decide)]
  · change (⟨c.child.reg 11#5, 64⟩ : Region) = ⟨c.view.reg 11#5, 64⟩
    rw [data.2.2.2.1]
  · change (⟨c.child.reg 2#5 - 1184#64, 1184⟩ : Region) = regionSlice (stackRegion (c.view.reg 2#5) 1360) 0 1184
    rw [data.2.1, BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
    rfl

theorem Invocation.childProtected {base} (c : Invocation base) :
    ∀ p, c.childMemory.scope.protected p → c.memory.scope.protected p := by
  intro p
  rintro ((input | image) | (output | frame))
  · exact .inr (.inr (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (c.childRegions.1 ▸ input)))
  · exact .inl (.inr (.inr (c.childRegions.2.2.2 ▸ image)))
  · exact .inr (.inl (c.childRegions.2.1 ▸ output))
  · exact .inr (.inr (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (c.childRegions.2.2.1 ▸ frame)))

private theorem sectionFits : ∀ fragment ∈ instructionSections, fragment.1 + byteLength fragment.2 + 2 ≤ 3032 := by
  intro fragment membership
  unfold instructionSections at membership
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem Invocation.childSHAExec {base es} (c : Invocation base)
    (path : BorrowedSailTrace c.memory.scope.protected c.view es c.child) (p : Addr)
    (hit : c.childMemory.image.Contains p) : c.child.mem.canExec p 1 = true := by
  unfold Arm64.Memory.canExec
  rw [allPerm_eq_of_perm path.permissions]
  exact c.memory.execOne _ p (.inr (show c.memory.sha.Contains p from c.childRegions.2.2.2 ▸ hit))

private theorem Invocation.childRead {base es} (c : Invocation base)
    (path : BorrowedSailTrace c.memory.scope.protected c.view es c.child) (p : Addr)
    (hit : c.childMemory.input.Contains p ∨ c.childMemory.frame.Contains p ∨ c.childMemory.image.Contains p) :
    c.child.mem.canRead p 1 = true := by
  apply path.keepsRead
  apply c.memory.readOne c.layout
  rcases hit with input | frame | image
  · exact .inr (.inl (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (c.childRegions.1 ▸ input)))
  · exact .inr (.inl (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (c.childRegions.2.2.1 ▸ frame)))
  · exact .inl (.inr (.inr (c.childRegions.2.2.2 ▸ image)))

private theorem Invocation.childWrite {base es} (c : Invocation base)
    (path : BorrowedSailTrace c.memory.scope.protected c.view es c.child) (p : Addr)
    (hit : c.childMemory.scope.exclusive p) : c.child.mem.canWrite p 1 = true := by
  unfold Arm64.Memory.canWrite
  rw [allPerm_eq_of_perm path.permissions]
  apply c.memory.writeOne c.layout
  rcases hit with output | frame
  · exact .inl (c.childRegions.2.1 ▸ output)
  · exact .inr (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (c.childRegions.2.2.1 ▸ frame))

theorem Invocation.narrowChild {base es} (c : Invocation base)
    (path : BorrowedSailTrace c.memory.scope.protected c.view es c.child) :
    PhysicalGrants (logicalState c.childMemory (descriptor c.seed) c.child).mem c.child.mem := by
  have admit := c.childRegions
  refine ⟨?_, ?_, ?_⟩
  · intro p read
    have touch := Crypto.Keccak256.read_bound read
    exact c.childRead path p (by
      rcases touch with header | payload | frame | image
      · refine .inl ?_
        change c.childMemory.input.Contains p
        have begin := c.childRegions.1
        have valid : c.childMemory.input.Valid :=
          begin.symm ▸ regionSlice_valid _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide)
        have bounds : c.childMemory.input.bytes = 56 := rfl
        have eq : c.childMemory.header = regionSlice c.childMemory.input 8 16 := rfl
        exact regionSlice_inside c.childMemory.input 8 16 valid (by change 8 + 16 ≤ 56; decide) p (eq ▸ header)
      · refine .inl ?_
        have begin := c.childRegions.1
        have valid : c.childMemory.input.Valid :=
          begin.symm ▸ regionSlice_valid _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide)
        have bounds : c.childMemory.input.bytes = 56 := rfl
        have eq : c.childMemory.payload (descriptor c.seed) = regionSlice c.childMemory.input 24 32 := by
          simp [Crypto.Keccak256.CallMemory.payload, descriptor, regionSlice, ByteArray.size]
        exact regionSlice_inside c.childMemory.input 24 32 valid (by change 24 + 32 ≤ 56; decide) p (eq ▸ payload)
      · exact .inr (.inl frame)
      · exact .inr (.inr image))
  · intro p write
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] using
      c.childWrite path p (Crypto.Keccak256.write_bound write)
  · intro p executable
    simpa only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true] using
      c.childSHAExec path p (Crypto.Keccak256.exec_bound executable)

theorem Invocation.childAdmitted {base es} (c : Invocation base)
    (path : BorrowedSailTrace c.memory.scope.protected c.view es c.child) :
    CallerEntry (shaBase base) c.child (descriptor c.seed) 56 (machineAuthority c.child.mem) := by
  have ranges := c.childRegions
  have facts := c.childControl
  have available := Crypto.HMACSHA256.frame_base_end (c.view.reg 2#5) 176 (by have h : 1360 ≤ (c.view.reg 2#5).toNat := c.space; omega)
  have stackAlign : (c.child.reg 2#5).toNat % 16 = 0 := by
    rw [facts.2.1]
    exact stackRegion_aligned (c.view.reg 2#5) 176 c.stackAlign (by decide) (by have h : 1360 ≤ (c.view.reg 2#5).toNat := c.space; omega)
  have mem : c.childMemory.Valid (descriptor c.seed) (machineAuthority c.child.mem) := by
    refine ⟨by simp [descriptor, Crypto.Reference.ByteList.WellFormed], by change 56 < 2^64; decide, by change 56 ≤ 56; decide,
      ranges.1.symm ▸ regionSlice_valid _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide),
      ranges.2.1.symm ▸ c.layout.outputValid,
      ranges.2.2.1.symm ▸ regionSlice_valid _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide),
      ranges.2.2.2.symm ▸ c.layout.shaValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun p h => c.childRead path p (.inl h), fun p h => c.childRead path p (.inr (.inl h)),
      fun p h => c.childRead path p (.inr (.inr h)),
      fun p h => c.childWrite path p (.inr h), fun p h => c.childWrite path p (.inl h)⟩
    · change (c.child.reg 10#5).toNat % 8 = 0
      rw [facts.2.2.1]
      omega
    · change (c.child.reg 11#5).toNat % 8 = 0
      rw [facts.2.2.2.1]
      exact c.digestAlign
    · exact fun p h => c.layout.outputFrame p ⟨ranges.2.1 ▸ h.1,
        regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (ranges.1 ▸ h.2)⟩
    · exact fun p h => c.layout.outputFrame p ⟨ranges.2.1 ▸ h.1,
        regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (ranges.2.2.1 ▸ h.2)⟩
    · exact fun p h => c.layout.outputSha p ⟨ranges.2.1 ▸ h.1, ranges.2.2.2 ▸ h.2⟩
    · rw [ranges.2.2.1, ranges.1]
      exact regionSlices_disjoint c.memory.frame 0 1184 1184 56 c.layout.frameValid (by decide) (by change 1184 + 56 ≤ 1360; decide)
    · exact fun p h => c.layout.frameSha p
        ⟨regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (ranges.2.2.1 ▸ h.1), ranges.2.2.2 ▸ h.2⟩
  refine ⟨mem, expandHashEntry_encodes (expandSave c.view) c.seed c.encoding, mem.inputAligned, ?_, ?_,
    ?_, facts.1, stackAlign, ?_, ?_⟩
  · have text := c.shaRAM.1
    have baseBound : 3920 ≤ base.toNat := by
      by_contra! h
      have finish := c.shaRAM.2
      unfold shaBase at finish
      rw [BitVec.toNat_sub] at finish
      change (2^64 - 3920 + base.toNat) % 2^64 + 3032 ≤ 4294967296 at finish
      rw [Nat.mod_eq_of_lt (by omega : 2^64 - 3920 + base.toNat < 2^64)] at finish
      omega
    unfold shaBase
    rw [BitVec.toNat_sub_of_le (show (3920#64 : Addr).toNat ≤ base.toNat from baseBound)]
    have := c.aligned
    change (base.toNat - 3920) % 8 = 0
    omega
  · intro fragment member j trips
    have bound := sectionFits fragment member
    exact c.childSHAExec path _ (caller_region_contains_offset _ mem.imageValid _ (by change fragment.1 + j < 3032; omega))
  · apply sameSHAImage c.shaCode
    intro j hit
    let p := shaBase base + BitVec.ofNat 64 j
    have readOnly : ((c.view.mem.perm p).w && !(c.view.mem.perm p).x) = false := by
      cases hw : ((c.view.mem.perm p).w && !(c.view.mem.perm p).x)
      · rfl
      · have exclusive := (c.scoped c.cpu.mem).write p hw
        have included := caller_region_contains_offset c.memory.sha c.layout.shaValid j hit
        exact (c.memory.noSharedWrite c.layout p (.inr (.inr included)) exclusive).elim
    exact path.keepsUnwritable p readOnly
  · rw [facts.2.1]
    have := c.space
    change 1360 ≤ (c.view.reg 2#5).toNat at this
    omega
  · rw [facts.2.2.2.2.2]
    exact forwardEven base 78 (by have := c.aligned; omega) (by decide)

end Crypto.Ed25519.Expand.RISCV64

import Proofs.Ed25519PublicKey.ARM64CallerStack

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

private theorem expandCursor (s : Arm64.State) :
    let site := runDecoded publicKeyExpandArgs s
    site.pc = s.pc + 12#64 ∧ site.status = s.status := by
  change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64 ∧ s.status = s.status
  simp [BitVec.add_assoc]

private theorem linkedCursor (s : Arm64.State) (d : Word) :
    (linkedBranch s d).pc = s.pc + d ∧ (linkedBranch s d).status = s.status :=
  ⟨rfl, rfl⟩

private theorem publicExpandSiteCursor (s : Arm64.State) :
    (publicKeyExpandSite s).pc = (publicKeySaved s).pc + 12#64 ∧
    (publicKeyExpandSite s).status = (publicKeySaved s).status :=
  expandCursor (publicKeySaved s)

private theorem publicExpandBranchCursor (s : Arm64.State) :
    (publicKeyExpandEntry s).pc = (publicKeyExpandSite s).pc + (832#64 - 44#64) ∧
    (publicKeyExpandEntry s).status = (publicKeyExpandSite s).status :=
  linkedCursor (publicKeyExpandSite s) (832#64 - 44#64)

attribute [local irreducible] publicKeySaved publicKeyExpandSite publicKeyExpandEntry

set_option maxRecDepth 8192 in
theorem publicKey_entryCursor (windows : Bool) (base : Word) (s : Arm64.State)
    (pc : s.pc = base) (running : s.status = .Running)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (available : 1504 ≤ s.sp.toNat)
    (readable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (writable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true) :
    (publicKeySaved s).pc = base + 32#64 ∧ (publicKeySaved s).status = .Running ∧
    (publicKeyExpandSite s).pc = base + 44#64 ∧ (publicKeyExpandSite s).status = .Running ∧
    (publicKeyExpandEntry s).pc = base + 832#64 ∧ (publicKeyExpandEntry s).status = .Running := by
  have grant i := publicKey_savedSlot_grants windows s available readable stable writable i
  obtain ⟨_, _, savedPC, savedLive⟩ :=
    publicKeySaved_effect s aligned frameAligned (fun i => (grant i).2)
  have saveCursor : (publicKeySaved s).pc = base + 32#64 := by rwa [pc] at savedPC
  have saveStatus := savedLive.trans running
  obtain ⟨sitePC, siteLive⟩ := publicExpandSiteCursor s
  have source : (publicKeyExpandSite s).pc = base + 44#64 := by
    rw [sitePC, saveCursor, BitVec.add_assoc]
    rfl
  have live := siteLive.trans saveStatus
  obtain ⟨entryPC, entryLive⟩ := publicExpandBranchCursor s
  refine ⟨saveCursor, saveStatus, source, live, ?_, entryLive.trans live⟩
  rw [entryPC, source, BitVec.add_assoc]
  rfl

end Crypto.Ed25519.PublicKey.ARM64

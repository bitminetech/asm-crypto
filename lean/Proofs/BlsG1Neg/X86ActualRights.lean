import Proofs.BlsG1Neg.X86ActualFragments
import Proofs.BlsFpNeg.X86StandardEntryPath

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinate_valid coordinate_inside)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 8192 in
theorem Invocation.wrapperRights {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    CodeAuthority (image accelerated) base c.authority := by
  refine ⟨?_, c.nonWritableCode⟩
  intro j hj
  exact c.permitsCode _ (.inl (caller_region_contains_offset _ c.wrapperExtent j (by
    have size : byteLength (image accelerated) = 328 := by cases accelerated <;> decide +kernel
    change j < 328
    simpa only [size] using hj)))

theorem Invocation.childRights {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    CodeAuthority Crypto.BlsFpNeg.StandardImage.x86Instructions (childBase accelerated base) c.authority := by
  refine ⟨?_, c.nonWritableCode⟩
  intro j hj
  exact c.permitsCode _ (.inr (caller_region_contains_offset _ c.childExtent j (by
    simpa [childRegion, Crypto.BlsFpNeg.StandardImage.x86Instructions, byteLength] using hj)))

theorem call_at (accelerated : Bool) :
    decodeAt wrapperDecoder (image accelerated) callOffset = some (callInstr accelerated) := by
  cases accelerated <;> decide +kernel

set_option maxRecDepth 8192 in
theorem Invocation.callReplay {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (code : loaded (image accelerated) base (prepared c.cpu)) :
    LinkedReplay accelerated base c.authority (prepared c.cpu)
      [((prepared c.cpu).rip, callInstr accelerated,
        [⟨true, (prepared c.cpu).regs.get .rsp - 8#64, 8⟩])] (called accelerated c.cpu) := by
  have pre := prefix_public c.cpu c.live
  have site : (prepared c.cpu).rip = base + BitVec.ofNat 64 callOffset := by
    rw [pre.2.2.2.1, c.pc]
    rfl
  have fetch := fetch_loaded code site (by decide) (call_at accelerated)
  have rights : Crypto.HMACSHA256.X86_64.PermittedAccesses c.authority (prepared c.cpu)
      (callInstr accelerated) [⟨true, (prepared c.cpu).regs.get .rsp - 8#64, 8⟩] := by
    constructor
    · rintro _ ⟨j, hj, rfl⟩
      change j < 5 at hj
      rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
      have size : byteLength (image accelerated) = 328 := by cases accelerated <;> decide +kernel
      apply c.wrapperRights.code
      rw [size]
      simp only [callOffset]
      omega
    · intro a ha p hp
      obtain rfl := List.mem_singleton.mp ha
      have slot : (prepared c.cpu).regs.get .rsp - 8#64 = (frameRegion c.cpu).base := by
        rw [pre.2.2.1]
        simp [frameRegion, BitVec.sub_sub]
      rw [slot] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      apply c.permitsWrite _ (.inr ?_)
      apply caller_region_contains_offset _ c.frameExtent j
      change j < 112
      change j < 8 at hj
      omega
  exact .step (r := .wrapper) pre.2.2.2.2 fetch (.directCall _ rfl) rfl rights (.nil _)

set_option maxRecDepth 8192 in
theorem Invocation.childGrants {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    Crypto.BlsFpNeg.X86_64.Standard.ActualRules.EntryGrants (childBase accelerated base)
      c.authority (called accelerated c.cpu) := by
  have pub := call_public accelerated base c.cpu c.pc c.live c.childCanonical
  refine ⟨c.childRights.code, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [pub.2.1]
    change canonical (stageAddress c.cpu + BitVec.ofNat 64 j) = true ∧ c.authority.readable (stageAddress c.cpu + BitVec.ofNat 64 j)
    rw [stage_frame]
    apply c.permitsRead _ (.inr (.inr (.inl ?_)))
    have hit := caller_region_contains_offset _ c.yDomain.stageValid j (by simpa [Crypto.BlsG1Neg.copyRegion] using hj)
    exact frame_piece_inside c.cpu c.frameExtent 8 48 (by decide) (by decide) _ (by simpa [stage_frame, Crypto.BlsG1Neg.copyRegion] using hit)
  · intro j hj
    apply c.permitsRead _ (.inr (.inr (.inr ?_)))
    exact caller_region_contains_offset _ c.constantExtent j hj
  · intro j hj
    rw [pub.2.2.1]
    apply c.permitsWrite _ (.inl ?_)
    apply coordinate_inside c.destinationExtent 1
    have hit := caller_region_contains_offset _ (coordinate_valid c.destinationExtent 1) j (by simpa [Crypto.BlsG1Neg.ARM64.coordinateRegion] using hj)
    simpa [xDestination, Crypto.BlsG1Neg.ARM64.coordinateRegion, coordinate] using hit
  · intro j hj
    rw [pub.2.2.2.1]
    apply c.permitsRead _ (.inr (.inr (.inl ?_)))
    have hit := caller_region_contains_offset _ c.yDomain.linkValid j hj
    exact frame_piece_inside c.cpu c.frameExtent 0 8 (by decide) (by decide) _ (by simpa [link_frame] using hit)

set_option maxRecDepth 8192 in
theorem Invocation.childReplay {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (code : loaded Crypto.BlsFpNeg.StandardImage.x86Instructions (childBase accelerated base) (called accelerated c.cpu)) :
    ∃ events, Crypto.BlsFpNeg.X86_64.Standard.ActualRules.Replay
      Crypto.BlsFpNeg.StandardImage.x86Instructions (childBase accelerated base) c.authority
      (called accelerated c.cpu) Crypto.BlsFpNeg.X86_64.Standard.fullCode events (afterFp accelerated c.cpu) := by
  have pub := call_public accelerated base c.cpu c.pc c.live c.childCanonical
  obtain ⟨events, replay⟩ := Crypto.BlsFpNeg.X86_64.Standard.ActualRules.entry_path pub.1 code pub.2.2.2.2.2 c.childGrants c.nonWritableCode
  exact ⟨events, replay⟩

#print axioms Invocation.childReplay
#print axioms Invocation.callReplay
end Crypto.BlsG1Neg.X86Profiles

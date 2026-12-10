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

#print axioms Invocation.callReplay
end Crypto.BlsG1Neg.X86Profiles

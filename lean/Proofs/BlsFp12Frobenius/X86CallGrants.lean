import Proofs.BlsFp12Frobenius.X86Geometry

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem callee_transfer {base : Val} (c : Invocation base) {s : Cpu} (which : Callee)
    (code : loaded selectedInstructions base s) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 which.offset)
    (sp : s.regs.get .rsp = scratch c.cpu) :
    Path base c.authority s [which.event s] (callState s (which.address base) (which.resume base)) := by
  have insn : decodeAt decodeChunk selectedInstructions which.offset = some which.op := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> cases which <;> decide +kernel
  have bound : which.offset < 2^64 := by cases which <;> decide +kernel
  have fetched := fetch_loaded code pc bound insn
  have grants : PermittedAccesses c.authority s which.op (which.event s).2.2 := by
    refine ⟨?_, ?_⟩
    · rintro p ⟨j, ji, rfl⟩
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply (c.executeImage .wrapper).code
      cases ‹FeatureProfile› with | mk fast => cases fast <;> cases which <;>
        change _ < 208 <;>
        change j < 5 at ji <;> simp only [Callee.offset] <;> omega
    · intro access hit p held
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, fits, rfl⟩ := held
      change j < 8 at fits
      rw [sp]
      have calledSP : (callState s (which.address base) (which.resume base)).regs.get .rsp = scratch c.cpu - 8#64 := by
        simp [callState, Regs.get_set_same, sp]
      have region := callee_link calledSP
      have loan : (BlsFp2MulStandard.X86_64.linkRegion (callState s (which.address base) (which.resume base))).Valid := by
        rw [region]
        exact slice_valid _ 312 8 (child_valid c) (by change 320 ≤ 320; decide) (by decide)
      have inSlot := caller_region_contains_offset _ loan j fits
      change (BlsFp2MulStandard.X86_64.linkRegion (callState s (which.address base) (which.resume base))).Contains
        ((callState s (which.address base) (which.resume base)).regs.get .rsp + BitVec.ofNat 64 j) at inSlot
      rw [region, calledSP] at inSlot
      exact c.stackWrite _ (child_inside c _ (slice_inside _ 312 8 (child_valid c)
        (by change 320 ≤ 320; decide) (by decide) _ inSlot))

  have target : canonical (which.address base) = true := by
    cases which
    · have inside : 0 < byteLength (Image.negate).bytes := by
        cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
      have grant := ((c.executeImage .negate).code 0 inside).1
      simpa only [Callee.address, Image.base, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant
    · have inside : 0 < byteLength (Image.multiply .wrapper).bytes := by
        cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
      have grant := ((c.executeImage (.multiply .wrapper)).code 0 inside).1
      simpa only [Callee.address, Image.base, BlsFp2MulStandard.X86_64.imageAddress,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant
  exact .call which live fetched pc target grants (.nil _)

end Crypto.BlsFp12Frobenius.X86_64

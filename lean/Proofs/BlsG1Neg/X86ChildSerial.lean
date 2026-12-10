import Proofs.BlsG1Neg.X86Protected

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside pointAt)
open Crypto.BlsFpNeg.X86_64.Standard (memoryWords writeWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (byteView byteView_read64)

theorem Invocation.childCanonical {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    canonical (childBase accelerated base) = true := by
  have rights := c.permitsCode (childBase accelerated base) (.inr ?_)
  · exact rights.1
  · have inside := caller_region_contains_offset (childRegion accelerated base) c.childExtent 0 (by simp [childRegion])
    simpa [childRegion] using inside

theorem Invocation.resumeCanonical {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    canonical (base + 291#64) = true := by
  have inside := caller_region_contains_offset (wrapperRegion base) c.wrapperExtent 291 (by simp [wrapperRegion])
  exact (c.permitsCode _ (.inl (by simpa [wrapperRegion] using inside))).1

theorem Invocation.yCanonical {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    (memoryWords c.cpu (ySource c.cpu)).value < Crypto.BlsFpNeg.modulus := by
  have valid := c.point.2.1
  simpa [Crypto.BlsG1Neg.Valid, Crypto.BlsFpNeg.Valid, pointAt, ySource, xSource, coordinate,
    memoryWords, Crypto.BlsFpNeg.ARM64.readWords, byteView_read64, Crypto.BlsFpNeg.ofLE_words] using valid

theorem Invocation.linkOutputApart {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (i : Fin 8) : 48 ≤ (linkAddress c.cpu + BitVec.ofNat 64 i.val - (c.cpu.regs.get .rsi + 48#64)).toNat := by
  have outputValid : (⟨c.cpu.regs.get .rsi + 48#64, 48⟩ : Region).Valid := by
    simpa [xDestination, coordinateRegion, coordinate] using coordinate_valid c.destinationExtent 1
  have linkValid := c.yDomain.linkValid
  let p := linkAddress c.cpu + BitVec.ofNat 64 i.val
  have inLink : (⟨linkAddress c.cpu, 8⟩ : Region).Contains p :=
    caller_region_contains_offset _ linkValid _ i.isLt
  have inFrame : (frameRegion c.cpu).Contains p := by
    apply frame_piece_inside c.cpu c.frameExtent 0 8 (by decide) (by decide) p
    simpa [link_frame] using inLink
  apply caller_outside_delta _ outputValid p
  intro hit
  have output : (Crypto.BlsG1Neg.ARM64.wholePoint (xDestination c.cpu)).Contains p := by
    apply coordinate_inside c.destinationExtent 1
    simpa [xDestination, coordinateRegion, coordinate] using hit
  exact c.frameDestination p ⟨inFrame, output⟩

set_option maxRecDepth 8192 in
theorem Invocation.childSerial {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    let original := memoryWords c.cpu (ySource c.cpu)
    let out := afterFp accelerated c.cpu
    byteView out.mem = writeWords (byteView (called accelerated c.cpu).mem)
      (c.cpu.regs.get .rsi + 48#64) (Crypto.BlsFpNeg.negateWords original) ∧
    out.ms = none ∧ out.rip = base + 291#64 ∧ out.regs.get .rsp = stageAddress c.cpu ∧
    out.regs.get .rax = 0#64 ∧ (Crypto.BlsFpNeg.negateWords original).value =
      Crypto.BlsFpNeg.ethlibReference original.bytes := by
  exact child_y_effect accelerated base c.cpu c.pc c.live c.childCanonical c.resumeCanonical
    (c.constantAtChild c.childCanonical) c.yCanonical c.linkOutputApart c.yDomain

#print axioms Invocation.childSerial
end Crypto.BlsG1Neg.X86Profiles

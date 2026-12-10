import Proofs.BlsG1Neg.X86ActualScope

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsFpNeg.X86_64.Standard (memoryWords)

/-- A six-word read-only region disjoint from every wrapper store. -/
structure ProtectedField (s : Cpu) (source : Val) : Prop where
  valid : (copyRegion source 6).Valid
  saved : (copyRegion source 6).Disjoint (copyRegion (savedAddress s) 6)
  x : (copyRegion source 6).Disjoint (copyRegion (xDestination s) 6)
  z : (copyRegion source 6).Disjoint (copyRegion (zDestination s) 6)
  stage : (copyRegion source 6).Disjoint (copyRegion (stageAddress s) 6)
  link : (copyRegion source 6).Disjoint (⟨linkAddress s, 8⟩ : Region)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prepared_preserves_field (s : Cpu) (live : s.ms = none) (domain : YDomain s)
    (source : Val) (rights : ProtectedField s source) :
    memoryWords (prepared s) source = memoryWords s source := by
  let m0 := (pushed s).mem
  let m1 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m0 (xSource s) (xDestination s)
  let m2 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m1 (zSource s) (zDestination s)
  let m3 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m2 (ySource s) (stageAddress s)
  have keepStage : memoryWords {s with mem := m3} source = memoryWords {s with mem := m2} source :=
    copied_preserves_words {s with mem := m2} source (ySource s) (stageAddress s)
      rights.valid domain.yValid domain.stageValid domain.yStage rights.stage
  have keepZ : memoryWords {s with mem := m2} source = memoryWords {s with mem := m1} source :=
    copied_preserves_words {s with mem := m1} source (zSource s) (zDestination s)
      rights.valid domain.zSrcValid domain.zDstValid domain.zDisjoint rights.z
  have keepX : memoryWords {s with mem := m1} source = memoryWords {s with mem := m0} source :=
    copied_preserves_words {s with mem := m0} source (xSource s) (xDestination s)
      rights.valid domain.xSrcValid domain.xDstValid domain.xDisjoint rights.x
  have keepSaved : memoryWords (pushed s) source = memoryWords s source :=
    push_preserves_words s source rights.valid domain.savedValid rights.saved
  have memory := prefix_memory s live
  have read := congrArg (fun m => memoryWords {s with mem := m} source) memory
  have first : memoryWords (prepared s) source = memoryWords {s with mem := m3} source := by
    simpa only [memoryWords, m0, m1, m2, m3, xSource, xDestination, zSource, zDestination,
      ySource, stageAddress, BitVec.add_zero] using read
  exact first.trans (keepStage.trans (keepZ.trans (keepX.trans keepSaved)))

set_option maxRecDepth 8192 in
theorem called_preserves_field (accelerated : Bool) (base : Val) (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (childDelta accelerated)) = true)
    (domain : YDomain s) (source : Val) (rights : ProtectedField s source) :
    memoryWords (called accelerated s) source = memoryWords s source := by
  have pre := prefix_public s live
  have preserve := write_link_preserves_words (prepared s) source (linkAddress s) (base + 308#64)
    rights.valid domain.linkValid rights.link
  have slot : (prepared s).regs.get .rsp - 8#64 = linkAddress s := by
    rw [pre.2.2.1, BitVec.sub_sub]
    rfl
  rw [call_effect accelerated base s pc live target, slot]
  exact preserve.trans (prepared_preserves_field s live domain source rights)

theorem Invocation.constantProtected {accelerated : Bool} {base : Val}
    (c : Invocation accelerated base) : ProtectedField c.cpu (constantRegion accelerated base).base := by
  let s := c.cpu
  let source := (constantRegion accelerated base).base
  have valid : (copyRegion source 6).Valid := by
    simpa [copyRegion, source, constantRegion] using c.constantExtent
  have shared (p : Val) (inside : (copyRegion source 6).Contains p) :
      (scope accelerated base s).shared p := by
    exact .inr (.inr (.inl inside))
  have frame (off width : Nat) (positive : off < 112) (bound : off + width ≤ 112) :
      (copyRegion source 6).Disjoint (⟨(frameRegion s).base + BitVec.ofNat 64 off, width⟩ : Region) := by
    intro p both
    exact c.separation p (shared p both.1)
      (.inr (frame_piece_inside s c.frameExtent off width positive bound p both.2))
  have output (i : Fin 3) : (copyRegion source 6).Disjoint
      (copyRegion (Crypto.BlsG1Neg.ARM64.coordinate (xDestination s) i) 6) := by
    intro p both
    exact c.separation p (shared p both.1)
      (.inl (Crypto.BlsG1Neg.ARM64.coordinate_inside c.destinationExtent i both.2))
  refine ⟨valid, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [saved_frame, copyRegion] using frame 64 48 (by decide) (by decide)
  · simpa [xDestination, Crypto.BlsG1Neg.ARM64.coordinate] using output 0
  · simpa [zDestination, xDestination, Crypto.BlsG1Neg.ARM64.coordinate] using output 2
  · simpa [stage_frame, copyRegion] using frame 8 48 (by decide) (by decide)
  · simpa [link_frame] using frame 0 8 (by decide) (by decide)

theorem Invocation.constantAtChild {accelerated : Bool} {base : Val}
    (c : Invocation accelerated base)
    (target : canonical (childBase accelerated base) = true) :
    memoryWords (called accelerated c.cpu) (constantRegion accelerated base).base = Crypto.BlsFpNeg.modulusWords := by
  rw [called_preserves_field accelerated base c.cpu c.pc c.live target c.yDomain _ c.constantProtected]
  exact c.constants

#print axioms Invocation.constantAtChild
#print axioms Invocation.constantProtected
#print axioms called_preserves_field
#print axioms prepared_preserves_field
end Crypto.BlsG1Neg.X86Profiles

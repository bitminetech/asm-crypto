import Proofs.BlsG1Neg.X86Saved

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside coordinates_disjoint)

theorem Invocation.sourceValid {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Fin 3) :
    (copyRegion (coordinate (xSource c.cpu) i) 6).Valid := by
  simpa [copyRegion, coordinateRegion] using coordinate_valid c.sourceExtent i

theorem Invocation.outputValid {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Fin 3) :
    (copyRegion (coordinate (xDestination c.cpu) i) 6).Valid := by
  simpa [copyRegion, coordinateRegion] using coordinate_valid c.destinationExtent i

theorem Invocation.sourceOutput {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i j : Fin 3) :
    (copyRegion (coordinate (xSource c.cpu) i) 6).Disjoint
      (copyRegion (coordinate (xDestination c.cpu) j) 6) := by
  intro p both
  exact c.disjoint p ⟨coordinate_inside c.sourceExtent i both.1, coordinate_inside c.destinationExtent j both.2⟩

theorem Invocation.sourceSaved {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Fin 3) :
    (copyRegion (coordinate (xSource c.cpu) i) 6).Disjoint (copyRegion (savedAddress c.cpu) 6) := by
  intro p both
  have source := coordinate_inside c.sourceExtent i both.1
  have frame : (frameRegion c.cpu).Contains p := by
    apply frame_piece_inside c.cpu c.frameExtent 64 48 (by decide) (by decide) p
    simpa [saved_frame, copyRegion] using both.2
  exact c.separation p (.inr (.inr (.inr (.inl source)))) (.inr frame)

theorem Invocation.outputStage {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Fin 3) :
    (copyRegion (coordinate (xDestination c.cpu) i) 6).Disjoint (copyRegion (stageAddress c.cpu) 6) := by
  intro p both
  have output := coordinate_inside c.destinationExtent i both.1
  have frame : (frameRegion c.cpu).Contains p := by
    apply frame_piece_inside c.cpu c.frameExtent 8 48 (by decide) (by decide) p
    simpa [stage_frame, copyRegion] using both.2
  exact c.frameDestination p ⟨frame, output⟩

theorem Invocation.outputLink {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Fin 3) :
    (copyRegion (coordinate (xDestination c.cpu) i) 6).Disjoint (⟨linkAddress c.cpu, 8⟩ : Region) := by
  intro p both
  have output := coordinate_inside c.destinationExtent i both.1
  have frame : (frameRegion c.cpu).Contains p := by
    apply frame_piece_inside c.cpu c.frameExtent 0 8 (by decide) (by decide) p
    simpa [link_frame] using both.2
  exact c.frameDestination p ⟨frame, output⟩

theorem Invocation.outputCoordinates {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    {i j : Fin 3} (different : i ≠ j) :
    (copyRegion (coordinate (xDestination c.cpu) i) 6).Disjoint
      (copyRegion (coordinate (xDestination c.cpu) j) 6) := by
  exact coordinates_disjoint c.destinationExtent different

#print axioms Invocation.outputCoordinates
end Crypto.BlsG1Neg.X86Profiles

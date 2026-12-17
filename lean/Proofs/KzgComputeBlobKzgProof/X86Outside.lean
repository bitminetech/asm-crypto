import Proofs.KzgComputeBlobKzgProof.X86Stable
import Proofs.KzgComputeBlobKzgProof.X86Nested
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

namespace ParseRun
variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat}
  {c : Invocation rom profile base s size} {h : AtCall c u} {args : ParseArgs base s u size}
  {env : Environment c} {tick : Nat}
variable {out : Cpu} {events : Trace}
    (run : ParseRun h args env tick events out)
include run

theorem intact (before : Intact c u) : Intact c out := by
  constructor
  · intro p hit
    exact (run.keeps p (.inl hit) (fun owned =>
      c.mapping.apart p hit ((args.delegate (rom := rom) h.parent).exclusive p owned))).trans (before.shared p hit)
  · intro p hit
    have localHit := saves_inside c p hit
    have st := c.local_inside p localHit
    refine (run.keeps p (.inr (.inl st)) ?_).trans (before.saved p hit)
    intro owned
    rcases owned with st' | poly
    · exact args.separate h.parent p ⟨st',localHit⟩
    · rw [args.output_area] at poly
      exact c.mapping.stackStorage p ⟨st,h.ready.poly_inside p poly⟩

theorem unchanged (before : OutputSame c u) : OutputSame c out := by
  intro p hit
  refine (run.keeps p (.inr (.inr (.inr hit))) ?_).trans (before p hit)
  rintro (st|poly)
  · exact c.mapping.stackOutput p ⟨args.inside h.parent p st,hit⟩
  · rw [args.output_area] at poly
    exact c.mapping.outputScratch p ⟨hit,h.ready.poly_inside p poly⟩

theorem idle (before : Intact c u) : Idle c out := by
  exact ⟨run.intact before⟩

#print axioms idle
end ParseRun


end Crypto.Kzg.ComputeBlobKzgProof.X86_64

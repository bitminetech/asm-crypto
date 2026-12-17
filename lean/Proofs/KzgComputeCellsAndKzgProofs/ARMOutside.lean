import Proofs.KzgComputeCellsAndKzgProofs.ARMStable
import Proofs.KzgComputeCellsAndKzgProofs.ARMCoeffRun
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
open Crypto.Kzg.ComputeCells.ARM64 (linked_readable transform_readable)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

namespace ParseRun
variable {base : Word} {s u : State} {size : Nat}
  {c : Invocation rom base s size} {h : AtCall c u} {args : ParseArgs base s u size}
  {env : Environment rom base s size} {tick : Nat}
variable {out : State} {events : Trace}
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
  · exact hit.elim (fun a => c.mapping.stackOutput p ⟨args.inside h.parent p st,a⟩) (fun a => c.mapping.stackProof p ⟨args.inside h.parent p st,a⟩)
  · rw [args.output_area] at poly
    exact hit.elim (fun a => c.mapping.outputScratch p ⟨a,h.ready.poly_inside p poly⟩) (fun a => c.mapping.scratchProof p ⟨h.ready.poly_inside p poly,a⟩)

theorem idle (before : Intact c u) : Idle c out := by
  refine ⟨run.intact before,?_,?_⟩
  · intro p hit
    exact linked_readable run.path
      (nested_holds env tick (args.delegate (rom := rom) h.parent) hit) (h.read p hit)
  · intro p hit
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,run.permissions p (.inr hit)]
      using h.write p hit

#print axioms idle
end ParseRun

namespace CoeffRun
variable {base : Word} {s u : State} {size : Nat}
    {c : Invocation rom base s size} {h : AtCall c u} {args : CoeffArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.ARM64.poly u) u.mem 4096}
    {env : Environment rom base s size} {tick : Nat}

variable {fpcr : BitVec 32}
variable {out : State} {events : Trace} {inner : Trace}
    {limit : Nat} (run : CoeffRun h args canonical env tick fpcr limit events inner out)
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
    rcases owned with st' | table | poly
    · exact args.separate h.parent p ⟨st',localHit⟩
    · rw [args.table_area] at table
      exact c.mapping.stackStorage p ⟨st,h.ready.inverseRoots_inside p table⟩
    · rw [args.poly_area] at poly
      exact c.mapping.stackStorage p ⟨st,h.ready.poly_inside p poly⟩

theorem idle (before : Intact c u) : Idle c out := by
  refine ⟨run.intact before,?_,?_⟩
  · intro p hit
    exact transform_readable run.path
      (nested_holds env tick (args.delegate (rom := rom) h.parent) hit) (h.read p hit)
  · intro p hit
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,run.permissions p (.inr hit)]
      using h.write p hit

#print axioms idle
end CoeffRun


end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

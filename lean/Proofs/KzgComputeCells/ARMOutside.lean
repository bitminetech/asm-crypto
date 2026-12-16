import Proofs.KzgComputeCells.ARMStable
import Proofs.KzgComputeCells.ARMCoeffRun
import Proofs.KzgComputeCells.ARMExtendRun
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

namespace ParseRun
variable {base : Word} {s u : State} {size : Nat}
  {c : Invocation base s size} {h : AtCall c u} {args : ParseArgs base s u size}
  {env : Environment base s size} {tick : Nat}
variable {out : State} {events : Trace}
    (run : ParseRun h args env tick events out)
include run

theorem intact (before : Intact c u) : Intact c out := by
  constructor
  · intro p hit
    exact (run.keeps p (.inl hit) (fun owned =>
      c.mapping.apart p hit ((args.delegate h.parent).exclusive p owned))).trans (before.shared p hit)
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
  refine ⟨run.intact before,?_,?_⟩
  · intro p hit
    exact linked_readable run.path
      (nested_holds env tick (args.delegate h.parent) hit) (h.read p hit)
  · intro p hit
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,run.permissions p (.inr hit)]
      using h.write p hit

#print axioms idle
end ParseRun

namespace CoeffRun
variable {base : Word} {s u : State} {size : Nat}
    {c : Invocation base s size} {h : AtCall c u} {args : CoeffArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.ARM64.poly u) u.mem 4096}
    {env : Environment base s size} {tick : Nat}

variable {fpcr : BitVec 32}
variable {out : State} {events : Trace} {inner : Trace}
    {limit : Nat} (run : CoeffRun h args canonical env tick fpcr limit events inner out)
include run

theorem intact (before : Intact c u) : Intact c out := by
  constructor
  · intro p hit
    exact (run.keeps p (.inl hit) (fun owned =>
      c.mapping.apart p hit ((args.delegate h.parent).exclusive p owned))).trans (before.shared p hit)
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
      (nested_holds env tick (args.delegate h.parent) hit) (h.read p hit)
  · intro p hit
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,run.permissions p (.inr hit)]
      using h.write p hit

#print axioms idle
end CoeffRun

namespace ExtendRun
variable {base : Word} {s u : State} {size : Nat}
    {c : Invocation base s size} {h : AtCall c u} {args : ExtendArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.ARM64.coeff u) u.mem 4096}
    {env : Environment base s size} {tick : Nat}

variable {fpcr : BitVec 32}
variable {out : State} {events : Trace}
    {limit : Nat} (run : ExtendRun h args canonical env tick fpcr limit events out)
include run

theorem intact (before : Intact c u) : Intact c out := by
  constructor
  · intro p hit
    exact (run.keeps p (.inl hit) (fun owned =>
      c.mapping.apart p hit ((args.delegate h.parent).exclusive p owned))).trans (before.shared p hit)
  · intro p hit
    have localHit := saves_inside c p hit
    have st := c.local_inside p localHit
    refine (run.keeps p (.inr (.inl st)) ?_).trans (before.saved p hit)
    intro owned
    rcases owned with st' | table | poly | output
    · exact args.separate h.parent p ⟨st',localHit⟩
    · rw [args.table_area] at table
      exact c.mapping.stackStorage p ⟨st,h.ready.forwardRoots_inside p table⟩
    · rw [args.poly_area] at poly
      exact c.mapping.stackStorage p ⟨st,h.ready.values_inside p poly⟩
    · rw [args.output_area] at output
      exact c.mapping.stackOutput p ⟨st,output⟩

#print axioms intact
end ExtendRun

end Crypto.Kzg.ComputeCells.ARM64

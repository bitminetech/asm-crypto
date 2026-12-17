import Proofs.KzgComputeBlobKzgProof.ARMValidateFrame
import Proofs.KzgComputeCells.ARMPermissions
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64
open Crypto.Kzg.ComputeCells.ARM64 (nested nested_holds restrict_event)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.Baseline (AccessEvent EnvironmentAccess CallAccess)
open Crypto.ARM64.Imported (BorrowEnvironment observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.Kzg.ComputeCells.ARM64 (Holds linked_keeps linked_permissions)

variable {base : Word} {s u : State} {size : Nat}
  {c : Invocation rom base s size} (load : ValidationLoad c) (h : AtCall c u) (args : ValidateArgs base s u size)
  (env : Environment rom base s size) (tick : Nat)

def validationEnv : (validationCall load h args).Environment :=
  nested env tick (args.delegate h load.covered)

structure ValidateRun (events : Trace) (out : State) : Prop where
  path : LinkedSchedule (Crypto.KzgValidateG1.ARM64.imageAt (validateBase base)) (validationEnv load h args env tick) 0 u events out
  result : Crypto.KzgValidateG1.ARM64.Result (validationCall load h args) out
  bound : events.length ≤ Crypto.KzgValidateG1.ARM64.instructionBound
  rights : ∀ e ∈ events, CallAccess (Crypto.KzgValidateG1.ARM64.scopeAt (validateBase base) u) (observedAccessEvent e)

namespace ValidateRun
variable {base : Word} {s u : State} {size : Nat}
  {c : Invocation rom base s size} {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
  {env : Environment rom base s size} {tick : Nat}
variable {out : State} {events : Trace}
    (run : ValidateRun load h args env tick events out)
include run

theorem allowed : Allowed rom base s size events := by
  have route := args.delegate h load.covered
  exact fun e seen => route.widen (run.rights e seen)

theorem keeps (p : Address) (hit : (scope rom base s size).protected p) (away : ¬(Crypto.KzgValidateG1.ARM64.scopeAt (validateBase base) u).exclusive p) :
    out.mem.cells p = u.mem.cells p := by
  have route := args.delegate h load.covered
  apply linked_keeps run.path (nested_holds env tick route hit)
  exact fun e he w => away ((run.rights e he).2.1 p w)

theorem intact (before : Intact c u) : Intact c out := by
  constructor
  · intro p hit
    exact (run.keeps p (.inl hit) (fun owned =>
      c.mapping.apart p hit ((args.delegate h load.covered).exclusive p owned))).trans (before.shared p hit)
  · intro p hit
    have localHit := saves_inside c p hit
    have st := c.local_inside p localHit
    refine (run.keeps p (.inr (.inl st)) ?_).trans (before.saved p hit)
    intro owned
    rcases owned with st' | poly
    · exact args.separate h.parent p ⟨st',localHit⟩
    · rw [args.output_area] at poly
      exact c.mapping.stackStorage p ⟨st,h.ready.point_inside p poly⟩

theorem unchanged (before : OutputSame c u) : OutputSame c out := by
  intro p hit
  refine (run.keeps p (.inr (.inr (.inr hit))) ?_).trans (before p hit)
  rintro (st|poly)
  · exact c.mapping.stackOutput p ⟨args.inside h.parent p st,hit⟩
  · rw [args.output_area] at poly
    exact c.mapping.outputScratch p ⟨hit,h.ready.point_inside p poly⟩

theorem idle (before : Intact c u) : Idle c out := by
  have route := args.delegate h load.covered
  refine ⟨run.intact before,?_,?_⟩
  · exact fun p hit => Crypto.Kzg.ComputeCells.ARM64.linked_readable run.path
      (nested_holds env tick route hit) (h.read p hit)
  · intro p hit
    have keep := linked_permissions run.path (nested_holds env tick route (.inr hit))
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,keep] using h.write p hit

#print axioms idle
end ValidateRun

end Crypto.Kzg.ComputeBlobKzgProof.ARM64

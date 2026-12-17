import Proofs.KzgComputeBlobKzgProof.X86ValidateFrame
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64
open Crypto.Kzg.ComputeCells.X86_64 (nested nested_holds restrict_event)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.Baseline (AccessEvent EnvironmentAccess CallAccess)
open Crypto.X86_64 (ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.Kzg.ComputeCells.X86_64 (Holds linked_keeps)

variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat}
  {c : Invocation rom profile base s size} (load : ValidationLoad c) (h : AtCall c u) (args : ValidateArgs base s u size)
  (env : Environment c) (tick : Nat)

def validationEnv : (validationCall load h args).Environment :=
  nested env tick (args.delegate h load.covered)

structure ValidateRun (events : Trace) (out : Cpu) : Prop where
  path : Crypto.KzgValidateG1.X86_64.Scheduled (validationCall load h args) (validationEnv load h args env tick) events out
  result : Crypto.KzgValidateG1.X86_64.CallerResult (validationCall load h args) out
  bound : events.length ≤ Crypto.KzgValidateG1.X86_64.instructionBound profile.adx
  rights : ∀ e ∈ events, CallAccess (Crypto.KzgValidateG1.X86_64.scopeAt profile.adx (validateBase base) u) (ReportedAccess e.1 e.2.1 e.2.2)

namespace ValidateRun
variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat}
  {c : Invocation rom profile base s size} {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
  {env : Environment c} {tick : Nat}
variable {out : Cpu} {events : Trace}
    (run : ValidateRun load h args env tick events out)
include run

theorem allowed : Allowed rom profile base s size events := by
  have route := args.delegate h load.covered
  exact fun e seen => route.widen (run.rights e seen)

theorem keeps (p : Address) (hit : (scope rom profile base s size).protected p) (away : ¬(Crypto.KzgValidateG1.X86_64.scopeAt profile.adx (validateBase base) u).exclusive p) :
    out.mem.read p = u.mem.read p := by
  have route := args.delegate h load.covered
  apply linked_keeps run.path.1 (nested_holds env tick route hit)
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
  exact ⟨run.intact before⟩

#print axioms idle
end ValidateRun

end Crypto.Kzg.ComputeBlobKzgProof.X86_64

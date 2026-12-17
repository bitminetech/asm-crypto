import Proofs.KzgComputeBlobKzgProof.RISCVValidateFrame
import Proofs.KzgComputeCells.RISCVPermissions
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64
open Crypto.Kzg.ComputeCells.RISCV64 (nested nested_holds restrict_event)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.Baseline (AccessEvent EnvironmentAccess CallAccess)
open Crypto.RISCV64 (MemorySchedule Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)

open Crypto.Kzg.ComputeCells.RISCV64 (Holds sail_keeps sail_permissions)

variable {base : Addr} {s u : CPU} {size : Nat}
  {c : Invocation rom base s size} (load : ValidationLoad c) (h : AtCall c u) (args : ValidateArgs base s u size)
  (env : Environment rom base s size) (tick : Nat)

variable {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u)

def validationEnv : Crypto.KzgValidateG1.RISCV64.EnvironmentAt (Crypto.KzgValidateG1.RISCV64.scopeAt (validateBase base) u) where
  schedule := nested env.schedule tick (args.delegate h load.covered)
  event i := env.event (tick + i)
  permitted i t := restrict_event (args.delegate h load.covered) (env.permitted (tick + i) t)

structure ValidateRun (events : List Crypto.KzgValidateG1.RISCV64.Event) (last : Machine) (out : CPU) : Prop where
  path : Crypto.KzgValidateG1.RISCV64.CheckedRun (validateBase base) u (validationEnv load h args env tick).schedule m events last out
  bound : events.length ≤ Crypto.KzgValidateG1.RISCV64.instructionBound

namespace ValidateRun
variable {base : Addr} {s u : CPU} {size : Nat}
  {c : Invocation rom base s size} {load : ValidationLoad c} {h : AtCall c u} {args : ValidateArgs base s u size}
  {env : Environment rom base s size} {tick : Nat}

variable {m : Machine}
variable {out : CPU} {events : List Crypto.KzgValidateG1.RISCV64.Event} {last : Machine}
    (run : ValidateRun (m := m) load h args env tick events last out)
include run

theorem allowed : (∀ e ∈ events, e.owned (scope rom base s size)) := by
  have route := args.delegate h load.covered
  exact fun e seen a mem => route.widen (run.path.owned e seen a mem)

theorem keeps (p : Address) (hit : (scope rom base s size).protected p) (away : ¬(Crypto.KzgValidateG1.RISCV64.scopeAt (validateBase base) u).exclusive p) :
    out.mem.cells p = u.mem.cells p := by
  have route := args.delegate h load.covered
  apply run.path.run.caller_frame p (nested_holds env.schedule tick route hit)
  exact fun e he a mem w => away ((run.path.owned e he a mem).2.1 p w)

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
  · exact fun p hit => (run.path.run.caller_grants p (nested_holds env.schedule tick route hit)).2 (h.read p hit)
  · exact fun p hit => (run.path.run.caller_grants p (nested_holds env.schedule tick route (.inr hit))).1.trans (h.write p hit)

#print axioms idle
end ValidateRun

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64

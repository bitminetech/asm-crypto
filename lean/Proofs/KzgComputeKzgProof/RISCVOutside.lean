import Proofs.KzgComputeKzgProof.RISCVStable
import Proofs.KzgComputeKzgProof.RISCVNested
import Proofs.KzgComputeCells.RISCVReadable
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

open Crypto.Kzg.ComputeCells.RISCV64 (nested_holds sail_readable)
namespace ParseRun
variable {base : Addr} {s u : CPU} {size : Nat}
  {c : Invocation rom base s size} {h : AtCall c u} {args : ParseArgs base s u size}
  {env : Environment rom base s size} {tick : Nat}

variable {m : Machine} {board : ScalarBoard m} {initial : StateAgrees m u}
variable {out : CPU} {events : Trace} {last : Machine}
    (run : ParseRun h args env tick board initial events last out)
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
  · exact hit.elim (fun a => c.mapping.stackOutput p ⟨args.inside h.parent p st,a⟩) (fun a => c.mapping.stackAnswer p ⟨args.inside h.parent p st,a⟩)
  · rw [args.output_area] at poly
    exact hit.elim (fun a => c.mapping.outputScratch p ⟨a,h.ready.poly_inside p poly⟩) (fun a => c.mapping.answerScratch p ⟨a,h.ready.poly_inside p poly⟩)

theorem idle (before : Intact c u) : Idle c out := by
  refine ⟨run.intact before,?_,?_⟩
  · intro p hit
    exact sail_readable run.path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
      (nested_holds env.schedule tick (args.delegate (rom := rom) h.parent) hit) (h.read p hit)
  · intro p hit
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,run.permissions p (.inr hit)]
      using h.write p hit

#print axioms idle
end ParseRun


end Crypto.Kzg.ComputeKzgProof.RISCV64

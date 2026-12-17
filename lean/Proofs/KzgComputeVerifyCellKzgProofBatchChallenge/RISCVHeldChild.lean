import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHeldFrame
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVInvoked
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}

namespace Iteration
variable {i : Fin (j.size q)} {es : Record} {tick : Nat}
variable {last : Machine}
theorem Invoked.held (a : EntryData s b q fixed) (l : Launch s v u j.site.call base)
    {env : Crypto.RISCV64.MemorySchedule (ownership b (stack s) fixed).protected} {ctx : ParseEntry.Context b (stack s) fixed u}
    (actual : Invoked base a.regions env tick u ctx j i es w last) :
    HeldFrame s b u w := by
  cases actual with
  | commit h run | proof h run =>
    refine ⟨?_,(PointEntry.stable h a.regions env tick run).output,
      ⟨run.path.value.gp,run.path.value.tp⟩⟩
    intro p hit
    refine PointEntry.keeps h env tick run p (.inr (.inl (a.spill_inside p hit))) ?_
    rintro (st|dest)
    · exact l.frame.separate 2880 (by decide) p ⟨st,hit⟩
    · exact a.regions.stackStorage p ⟨a.spill_inside p hit,h.point_inside p dest⟩
  | cell h run =>
    refine ⟨?_,run.stable.output,
      ⟨run.result.fixed 3#5 (by decide),run.result.fixed 4#5 (by decide)⟩⟩
    intro p hit
    refine run.keeps p (.inr (.inl (a.spill_inside p hit))) ?_
    rintro (st|dest)
    · exact l.frame.separate 336 (by decide) p ⟨st,hit⟩
    · exact a.regions.stackStorage p ⟨a.spill_inside p hit,h.work p dest⟩

#print axioms Invoked.held
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

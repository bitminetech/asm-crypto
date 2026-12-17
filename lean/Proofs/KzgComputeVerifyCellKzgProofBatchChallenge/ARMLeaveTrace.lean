import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMBody
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMFront
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events savedRegister)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

namespace ReturnSite

private theorem finish_same (a : FinishReady s u) (c : FinishReady v w)
    (atPC : u.pc = w.pc) (level : u.sp = w.sp) (link : s.readReg64 .lr = v.readReg64 .lr) :
    decodedEvents finish u = decodedEvents finish w := by
  rw [finish_code]

  have lr : u.mem.read64 (u.sp + 8#64) = s.readReg64 .lr := a.saved 1
  have rr : w.mem.read64 (w.sp + 8#64) = v.readReg64 .lr := c.saved 1
  rw [restore_code_events u 96#64 a.aligned a.readable,restore_code_events w 96#64 c.aligned c.readable,
    lr,rr,link,atPC,level]

theorem trace_same (site : ReturnSite) (a : FinishReady s u) (c : FinishReady v w)
    (atPC : u.pc = w.pc) (level : u.sp = w.sp) (link : s.readReg64 .lr = v.readReg64 .lr) :
    (Block.leave site).trace u = (Block.leave site).trace w := by
  have eq : (site.prepared u).pc = (site.prepared w).pc ∧
      (site.prepared u).sp = (site.prepared w).sp := by
    cases site <;> first | exact ⟨atPC,level⟩ | exact ⟨congrArg (· + 4#64) atPC,level⟩
  have same := finish_same (site.prepare a).1 (site.prepare c).1 eq.1 eq.2 link
  rw [Block.trace,Block.trace,Block.code,site.split_code]
  cases site
  all_goals first | exact same | refine congrArg₂ List.cons ?_ same

  all_goals
    change (⟨u.pc,u.pc+4#64,u.sp,u.sp,[]⟩ : InstructionObservation) =
      ⟨w.pc,w.pc+4#64,w.sp,w.sp,[]⟩
    rw [atPC,level]

#print axioms trace_same
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

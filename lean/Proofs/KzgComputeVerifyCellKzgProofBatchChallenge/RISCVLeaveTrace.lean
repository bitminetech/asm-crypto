import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVBody
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVFront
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

open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
open Crypto.Kzg.FrInverse.RISCV64 (restored_frame_observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64 (Access memoryEvent)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

namespace ReturnSite

private theorem finish_same
    (atPC : u.pc = w.pc) (level : u.reg 2#5 = w.reg 2#5) :
    observations finish u = observations finish w := by
  rw [finish_code]

  rw [(restored_frame_observations u).1,(restored_frame_observations w).1,atPC,level]

theorem trace_same (site : ReturnSite) (a : FinishReady s u) (c : FinishReady v w)
    (atPC : u.pc = w.pc) (level : u.reg 2#5 = w.reg 2#5) :
    (Block.leave site).trace u = (Block.leave site).trace w := by
  have eq : (site.prepared u).pc = (site.prepared w).pc ∧
      (site.prepared u).reg 2#5 = (site.prepared w).reg 2#5 := by
    refine ⟨?_,(site.prepare a).1.stack.trans (a.stack.symm.trans
      (level.trans (c.stack.trans (site.prepare c).1.stack.symm)))⟩
    cases site <;> first | exact atPC | exact congrArg (· + 2#64) atPC
  have same := finish_same (u := site.prepared u) (w := site.prepared w) eq.1 eq.2
  rw [Block.trace,Block.trace,Block.code,site.split_code]
  cases site
  all_goals first | exact same | refine congrArg₂ List.cons ?_ same

  all_goals exact congrArg (fun p => [Access.fetch p 2]) atPC

#print axioms trace_same
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

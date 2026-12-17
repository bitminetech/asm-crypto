import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMBlocks
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (BorrowScope CallAccess Authority)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent CPUProjection
  BorrowEnvironment SameCellsOn)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

abbrev Trace := List InstructionObservation
abbrev ReplayAt (base : Word) := LinkedExecution (imageAt base)
def Allowed (scope : BorrowScope) (es : Trace) :=
  ∀ e ∈ es, CallAccess scope (observedAccessEvent e)

variable {s u : State} {base : BitVec 64} {scope : BorrowScope} {es : Trace}

namespace Block

def eval (block : Block) (s : State) := runDecoded block.code s
def trace (block : Block) (s : State) := decodedEvents block.code s

theorem trace_length (block : Block) (s : State) : (block.trace s).length = block.code.length := by
  exact Crypto.HMACSHA256.ARM64.decodedEvents_length _ _

theorem trace_bound (block : Block) (s : State) : (block.trace s).length ≤ 32 :=
  (block.trace_length s).le.trans block.bound

theorem replay (block : Block) (pc : s.pc = base + BitVec.ofNat 64 block.offset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (block.eval s).status = .Running) :
    ReplayAt base s (block.trace s) (block.eval s) :=
  straight block.checked pc loaded live

end Block

theorem schedule (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
    (path : ReplayAt base s es u) (rights : Allowed scope es) :
    ∃ out, LinkedSchedule (imageAt base) env tick s es out ∧ CPUProjection u = CPUProjection out ∧
      SameCellsOn scope.protected u.mem out.mem :=
  path.scheduled_owned env rights tick s rfl (fun _ _ => rfl)

#print axioms Block.replay
#print axioms Block.trace_bound
#print axioms schedule
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

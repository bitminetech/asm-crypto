import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexSchedule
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

namespace IndexMark.Context
variable {s u v : State} {b : Buffers} {stk : Region} {fixed : Region → Prop}
  {base : Address} {es : Trace}

def Segment (ctx : Context base b stk fixed s) (tick : Nat) (es : Trace) (u : State) :=
  LinkedSchedule (imageAt base) ctx.env tick s es u

structure Executed (ctx : Context base b stk fixed s) (tick : Nat) (es : Trace)
    (serial out : State) : Prop where
  path : ctx.Segment tick es out
  allowed : Allowed (ownership b stk fixed) es
  same : Coupled (ownership b stk fixed) serial out

structure Checked (ctx : Context base b stk fixed s) (es : Trace) (serial : State) : Prop where
  path : ReplayAt base s es serial
  allowed : Allowed (ownership b stk fixed) es

theorem Checked.execute {ctx : Context base b stk fixed s} (h : ctx.Checked es u) (tick : Nat) :
    ∃ v, ctx.Executed tick es u v := by
  obtain ⟨out,run,eq,held⟩ := schedule ctx.env tick h.path h.allowed
  exact ⟨out,run,h.allowed,Coupled.of_projection eq held⟩

theorem block (ctx : Context base b stk fixed s) {k : Block} (pc : Located base k s)
    (live : (k.eval s).status = .Running) (allowed : Allowed (ownership b stk fixed) (k.trace s)) :
    ctx.Checked (k.trace s) (k.eval s) :=
  ⟨k.replay pc ctx.code live,allowed⟩

#print axioms Checked.execute
#print axioms block
end IndexMark.Context
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

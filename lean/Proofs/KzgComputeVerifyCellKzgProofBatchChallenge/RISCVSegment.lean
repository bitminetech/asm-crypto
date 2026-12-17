import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexSchedule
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

namespace IndexMark.Context
variable {s u v : CPU} {b : Buffers} {stk : Region} {fixed : Region → Prop}
  {base : Address} {es : Trace}

def Segment (ctx : Context base b stk fixed s) (tick : Nat) (es : Trace) (u : CPU) :=
  ∃ last, SailWrapper ctx.env tick ctx.machine s es last u ∧
    StateAgrees last u ∧ SystemRegistersAgree ctx.machine last

structure Executed (ctx : Context base b stk fixed s) (tick : Nat) (es : Trace)
    (serial out : CPU) : Prop where
  path : ctx.Segment tick es out
  allowed : Allowed (ownership b stk fixed) es
  same : Coupled (ownership b stk fixed) serial out

structure Checked (ctx : Context base b stk fixed s) (es : Trace) (serial : CPU) : Prop where
  path : ReplayAt base s es serial
  allowed : Allowed (ownership b stk fixed) es

theorem Checked.execute {ctx : Context base b stk fixed s} (h : ctx.Checked es u) (tick : Nat) :
    ∃ v, ctx.Executed tick es u v := by
  obtain ⟨last,out,run,state,system,agree⟩ :=
    schedule ctx.env tick ctx.code ctx.place ctx.held ctx.ram h.path h.allowed ctx.board ctx.initial
  exact ⟨out,⟨last,run,state,system⟩,h.allowed,Coupled.of_agreement agree⟩

theorem block (ctx : Context base b stk fixed s) {k : Block} (pc : Located base k s)
    (data : Crypto.X25519.Invert.RISCV64.DataGrants k.code s)
    (allowed : Allowed (ownership b stk fixed) (k.trace s)) :
    ctx.Checked (k.trace s) (k.eval s) :=
  ⟨k.replay pc ctx.code ctx.exec data,allowed⟩

#print axioms Checked.execute
#print axioms block
end IndexMark.Context
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

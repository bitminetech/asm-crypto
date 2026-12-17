import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexSchedule
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

namespace IndexMark.Context
variable {s u v : Cpu} {b : Buffers} {stk : Region} {fixed : Region → Prop}
  {base : Address} {es : Trace}

def Segment (ctx : Context base b stk fixed s) (tick : Nat) (es : Trace) (u : Cpu) :=
  LinkedSchedule (mainFamily base) ctx.auth ctx.env tick s es u

structure Executed (ctx : Context base b stk fixed s) (tick : Nat) (es : Trace)
    (serial out : Cpu) : Prop where
  path : ctx.Segment tick es out
  allowed : Allowed (ownership b stk fixed) es
  same : Coupled (ownership b stk fixed) serial out

structure Checked (ctx : Context base b stk fixed s) (es : Trace) (serial : Cpu) : Prop where
  path : ReplayAt base ctx.auth s es serial
  allowed : Allowed (ownership b stk fixed) es

theorem Checked.execute {ctx : Context base b stk fixed s} (h : ctx.Checked es u) (tick : Nat) :
    ∃ v, ctx.Executed tick es u v := by
  obtain ⟨m,run,kept,_⟩ := schedule ctx.env tick ctx.scope ctx.held h.path
  exact ⟨_,run,h.allowed,Coupled.of_kept u m kept⟩

theorem block (ctx : Context base b stk fixed s) {k : Block} (pc : Located base k s)
    (data : Grants ctx.auth k.code s) (live : (k.eval s).ms = none) :
    ctx.Checked (k.trace s) (k.eval s) := by
  have path := k.replay pc ctx.code ctx.text data live
  exact ⟨path,path.borrowed_accesses ctx.scope⟩

#print axioms Checked.execute
#print axioms block
end IndexMark.Context
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMValidationRun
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

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

namespace DigestArgs

theorem checked (ctx : IndexMark.Context base b stk fixed s)
    (h : Working s b q q.m) (pc : Located base .hashArgs s) :
    ctx.Checked (trace base (s.sp) b q) (Block.hashArgs.eval s) := by
  have g := grants ctx h.ready
  have obs := observed h g
  unfold Located at pc
  rw [pc] at obs
  rw [trace,← obs]
  refine ctx.block pc ?_ (by rw [obs];exact safe ctx h.ready _)
  have live := (hash_arguments s b q h.table.complete h.dest h.m g.first g.third g.write).2.2.1
  exact live.trans ctx.live

def before (base sp : Address) (b : Buffers) (q : Request) :=
  record (trace base sp b q) ++ record (CallSite.hash.events base sp)

theorem before_bound (base sp : Address) (b : Buffers) (q : Request) :
    (before base sp b q).length ≤ 18 := by
  change 13 ≤ 18
  decide

structure Sent (r : Runtime base b q fixed) (entries : Array CellChallenge.Entry) (tick : Nat)
    (x y : Point) (v : State) : Prop where
  path : Route r tick x (before base r.top b q) y
  pending : DigestArgs base b q entries v
  incoming : Available r y
  launch : Launch r.start v y.cpu .hash base
  held : HeldFrame r.start b x.cpu y.cpu

theorem send (a : Active r x) (h : Working x.cpu b q q.m)
    (tr : Transcript b q entries) (pc : Located base .hashArgs x.cpu)
    (tick : Nat) :
    ∃ y v, Sent r entries tick x y v := by
  have proof := checked a.context h pc
  obtain ⟨args,level,frame⟩ := serial r.entry h tr pc (grants a.context h.ready)
  obtain ⟨z,path,ok,same⟩ := a.execute tick proof level
  rw [a.level] at path
  have pending := same.digestArgs args
  obtain ⟨y,v,call,avail,c,launch⟩ :=
    ok.dispatch (tick + (record (trace base r.top b q)).length) pending.pc
  exact ⟨y,v,.join (.items (.wrap path)) (.items (.wrap call)),
    c.digestArgs pending,avail,launch,
    ((frame.trans (same.held r.entry)).trans (c.held r.entry)).trans
      (launch.held r.entry)⟩

#print axioms checked
#print axioms send
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

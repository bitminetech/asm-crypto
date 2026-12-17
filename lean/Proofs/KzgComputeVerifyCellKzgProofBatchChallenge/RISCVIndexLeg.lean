import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVRoute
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
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

namespace IndexLeg

def before (base sp : Address) :=
  record (IndexArgs.report base sp) ++ record (CallSite.indices.events base sp)

def word (q : Request) := BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number

def report (base sp : Address) (q : Request) (es : Trace) : Record :=
  (before base sp ++ record es) ++ record (StatusSite.indices.events base sp (word q))

theorem bound (base sp : Address) (q : Request) (h : es.length ≤ 5 * q.n + 5) :
    (report base sp q es).length ≤ 5 * q.n + 10 := by
  have first : (before base sp).length = 3 := rfl
  have last : (StatusSite.indices.events base sp (word q)).length ≤ 2 := by change 1 ≤ 2;decide
  rw [report,List.length_append,List.length_append,first,Iteration.record_length,Iteration.record_length]
  omega

structure Sent (r : Runtime base b q fixed) (tick : Nat) (x y : Point) (v : CPU) : Prop where
  path : Route r tick x (before base r.top) y
  pending : IndexArgs base b q v
  available : Available r y
  launch : Launch r.start v y.cpu .indices base
  held : HeldFrame r.start b x.cpu y.cpu

theorem send (a : Active r x) (work : Working x.cpu b q q.m)
    (loc : Located base .indicesArgs x.cpu) (tick : Nat) :
    ∃ y v, Sent r tick x y v := by
  obtain ⟨z,path,ok,frame,args⟩ := IndexArgs.prepare a work loc tick
  obtain ⟨y,v,call,available,same,launch⟩ :=
    ok.dispatch (tick + (record (IndexArgs.report base r.top)).length) args.pc
  exact ⟨y,v,.join (.items (.wrap path)) (.items (.wrap call)),
    same.indexArgs args,available,launch,
    (frame.trans (same.held r.entry)).trans
      (launch.held r.entry)⟩

def Done (base : Address) (b : Buffers) (q : Request) (u : CPU) :=
  Working u b q q.m ∧ Located base (StatusSite.indices.dest (word q)) u ∧ statusWord u = word q

theorem Sent.finish (a : Sent r tick x y v)
    (run : IndexRun r (tick + (before base r.top).length) y es z) :
    ∃ t, Leg r tick x (report base r.top q es) t ∧ Done base b q t.cpu := by
  obtain ⟨active,work,link,status⟩ := run.arrive a.pending a.launch
  obtain ⟨t,leg,data,pc,value⟩ := StatusSite.indices.after_call active work link
    (tick + (before base r.top ++ record es).length)
  change statusWord z.cpu = word q at status
  rw [status] at leg pc value
  have first : Leg r tick x (before base r.top ++ record es) z :=
    ⟨a.path.join (.indices run),a.held.trans run.held,active⟩
  exact ⟨t,first.join leg,data,pc,value⟩

theorem pair (level : r.top = d.top) (li : IndexImage r) (ri : IndexImage d) (ta tb : Nat)
    (a : Active r x) (c : Active d y)
    (work : Working x.cpu b q q.m) (data : Working y.cpu b q q.m)
    (one : Located base .indicesArgs x.cpu) (two : Located base .indicesArgs y.cpu) :
    ∃ f z t, Both r d ta tb x y (5 * q.n + 10) f z t ∧
      Done base b q z.cpu ∧ Done base b q t.cpu := by
  obtain ⟨u,v,left⟩ := send a work one ta
  obtain ⟨w,o,right⟩ := send c data two tb
  obtain ⟨z,first⟩ := IndexRun.execute_checked li left.available left.pending left.launch
    (ta + (before base r.top).length)
  obtain ⟨t,last⟩ := IndexRun.execute_checked ri right.available right.pending right.launch
    (tb + (before base d.top).length)
  obtain ⟨p,l,done⟩ := left.finish first
  obtain ⟨j,h,other⟩ := right.finish last
  rw [← level] at h
  refine ⟨_,p,j,⟨l,h,bound _ _ _ ?_⟩,done,other⟩
  exact first.actual.bound

#print axioms Sent.finish
#print axioms pair
end IndexLeg
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

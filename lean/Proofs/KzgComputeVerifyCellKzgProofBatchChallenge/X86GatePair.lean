import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexLeg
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

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {site : ReturnSite}

def RejectAt (base : Address) (b : Buffers) (q : Request) (s u : Cpu) :=
  ∃ site : ReturnSite, Located base (.leave site) s ∧ Located base (.leave site) u ∧
    reference b.scratch.bytes q = (site.status (statusWord s),none) ∧
    reference b.scratch.bytes q = (site.status (statusWord u),none)

def ReadyAt (base : Address) (b : Buffers) (q : Request) (k : Block) (s u : Cpu) :=
  Working s b q q.m ∧ Working u b q q.m ∧ Located base k s ∧ Located base k u

theorem Iteration.check_pair (j : Iteration) (level : r.top = d.top) (ta tb : Nat)
    (prior : j.prior q) (left : AtTest r j 0 x) (right : AtTest d j 0 y) :
    ∃ f z t, Both r d ta tb x y (j.size q * Iteration.cost adx + 3) f z t ∧
      (RejectAt base b q z.cpu t.cpu ∨
        Scanned (j.validItem q) none ∧ ReadyAt base b q (afterBlock j.phase) z.cpu t.cpu ∧
        z.cpu.regs.get .rax = BitVec.ofNat 64 (j.phase.count q) ∧
        t.cpu.regs.get .rax = BitVec.ofNat 64 (j.phase.count q)) := by
  obtain ⟨z,t,f,result,l,h,one,two,scan,endL,endR,bound⟩ := full_pair level ta tb left right
  refine ⟨f,z,t,?_⟩
  cases result with
  | none =>
    cases endL with
    | success act work pc i1 =>
      cases endR with
      | success ok data loc i2 =>
        exact ⟨⟨⟨.items l,one,act⟩,⟨.items h,two,ok⟩,bound⟩,.inr ⟨scan,⟨work,data,pc,loc⟩,i1,i2⟩⟩
  | some i =>
    obtain ⟨act,pc,valL⟩ := endL.rejected prior scan
    obtain ⟨ok,loc,valR⟩ := endR.rejected prior scan
    exact ⟨⟨⟨.items l,one,act⟩,⟨.items h,two,ok⟩,bound⟩,.inl ⟨_,pc,loc,valL,valR⟩⟩

def indexBudget (q : Request) := 1 + (q.n * 3 + 1) * 32

theorem IndexMark.check_pair (level : r.top = d.top) (ta tb : Nat) (points : Scanned q.commitOK none)
    (a : Active r x) (c : Active d y) (start : ReadyAt base b q .startIndex x.cpu y.cpu) :
    ∃ f z t, Both r d ta tb x y (indexBudget q) f z t ∧
      (RejectAt base b q z.cpu t.cpu ∨
        Scanned q.indexOK none ∧ ReadyAt base b q .indicesArgs z.cpu t.cpu) := by
  obtain ⟨work,data,pc,loc⟩ := start
  obtain ⟨es,u,v,init,h,first,g,last⟩ := Restart.index.both level ta tb a c work data pc loc
  obtain ⟨z,t,xs,result,l,o,act,ok,one,two,scan,d1,d2,p1,p2,bound⟩ :=
    both level (ta + es.length) (tb + es.length) init.left.active init.right.active
      ⟨h,first⟩
      ⟨g,last⟩
  have tail : Both r d (ta + es.length) (tb + es.length) u v ((q.n * 3 + 1) * 32) (record xs) z t :=
    ⟨Leg.wrap l act one,Leg.wrap o ok two,by rw [Iteration.record_length];exact bound⟩
  refine ⟨_,z,t,init.join tail,?_⟩
  cases result with
  | none => exact .inr ⟨scan,d1,d2,p1,p2⟩
  | some i =>
    have value := (Rejection.index points i scan).result d1.ready
    exact .inl ⟨.badIndex,p1,p2,value,value⟩

theorem IndexLeg.check_pair (level : r.top = d.top) (li : IndexImage r) (ri : IndexImage d)
    (ta tb : Nat) (points : Scanned q.commitOK none) (indices : Scanned q.indexOK none)
    (a : Active r x) (c : Active d y) (start : ReadyAt base b q .indicesArgs x.cpu y.cpu) :
    ∃ f z t, Both r d ta tb x y (5 * q.n + 10) f z t ∧
      (RejectAt base b q z.cpu t.cpu ∨
        check (indexBytes q.cellIndices) = .ok ∧ ReadyAt base b q .startProof z.cpu t.cpu) := by
  obtain ⟨work,data,pc,loc⟩ := start
  obtain ⟨f,z,t,path,⟨left,p1,w1⟩,right,p2,w2⟩ := pair level li ri ta tb a c work data pc loc
  refine ⟨f,z,t,path,?_⟩
  unfold word at p1 p2 w1 w2
  cases result : check (indexBytes q.cellIndices) with
  | ok =>
    rw [result,StatusSite.dest,if_pos (by decide)] at p1 p2
    exact .inr ⟨rfl,left,right,p1,p2⟩
  | cellIndex =>
    rw [result,StatusSite.dest,if_neg (by decide)] at p1 p2
    rw [result] at w1 w2
    have value := (Rejection.cellIndex points indices result).result left.ready
    exact .inl ⟨.forward,p1,p2,by rw [w1];exact value,by rw [w2];exact value⟩

#print axioms Iteration.check_pair
#print axioms IndexMark.check_pair
#print axioms IndexLeg.check_pair
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

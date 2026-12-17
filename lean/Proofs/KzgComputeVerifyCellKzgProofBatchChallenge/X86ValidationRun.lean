import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86GatePair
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

def validationBudget (q : Request) (adx : Bool) :=
  (Iteration.size q .commit * Iteration.cost adx + 3) + indexBudget q + (5 * q.n + 10) +
    (1 + (Iteration.size q .proof * Iteration.cost adx + 3)) + (1 + (Iteration.size q .cell * Iteration.cost adx + 3))

def Validated (base : Address) (b : Buffers) (q : Request) (s u : Cpu) :=
  RejectAt base b q s u ∨ Accepted q ∧ ReadyAt base b q .hashArgs s u ∧
    s.regs.get .rax = BitVec.ofNat 64 q.n ∧ u.regs.get .rax = BitVec.ofNat 64 q.n

namespace ValidationRun

theorem proof_pair (level : r.top = d.top) (ta tb : Nat)
    (prior : Iteration.proof.prior q) (a : Active r x) (c : Active d y)
    (start : ReadyAt base b q .startProof x.cpu y.cpu) :
    ∃ f z t, Both r d ta tb x y (1 + (Iteration.size q .proof * Iteration.cost adx + 3)) f z t ∧
      (RejectAt base b q z.cpu t.cpu ∨
        Scanned q.proofOK none ∧ ReadyAt base b q .startCell z.cpu t.cpu) := by
  obtain ⟨work,data,pc,loc⟩ := start
  obtain ⟨es,u,v,init,h,first,g,last⟩ := Restart.proof.both level ta tb a c work data pc loc
  obtain ⟨f,z,t,path,result⟩ := Iteration.proof.check_pair level (ta + es.length) (tb + es.length)
    prior ⟨init.left.active,h,first⟩ ⟨init.right.active,g,last⟩
  refine ⟨_,z,t,init.join path,?_⟩
  rcases result with fail | ⟨scanned,ready,_⟩
  · exact .inl fail
  · exact .inr ⟨scanned,ready⟩

theorem cell_pair (level : r.top = d.top) (ta tb : Nat)
    (prior : Iteration.cell.prior q) (a : Active r x) (c : Active d y)
    (start : ReadyAt base b q .startCell x.cpu y.cpu) :
    ∃ f z t, Both r d ta tb x y (1 + (Iteration.size q .cell * Iteration.cost adx + 3)) f z t ∧
      (RejectAt base b q z.cpu t.cpu ∨
        Scanned q.cellOK none ∧ ReadyAt base b q .hashArgs z.cpu t.cpu ∧
        z.cpu.regs.get .rax = BitVec.ofNat 64 q.n ∧ t.cpu.regs.get .rax = BitVec.ofNat 64 q.n) := by
  obtain ⟨work,data,pc,loc⟩ := start
  obtain ⟨es,u,v,init,h,first,g,last⟩ := Restart.cell.both level ta tb a c work data pc loc
  obtain ⟨f,z,t,path,result⟩ := Iteration.cell.check_pair level (ta + es.length) (tb + es.length)
    prior ⟨init.left.active,h,first⟩ ⟨init.right.active,g,last⟩
  exact ⟨_,z,t,init.join path,result⟩

theorem pair (level : r.top = d.top) (li : IndexImage r) (ri : IndexImage d)
    (ta tb : Nat) (a : Iteration.AtTest r .commit 0 x) (c : Iteration.AtTest d .commit 0 y) :
    ∃ f z t, Both r d ta tb x y (validationBudget q adx) f z t ∧ Validated base b q z.cpu t.cpu := by
  obtain ⟨f,z,t,h,out⟩ := Iteration.commit.check_pair level ta tb trivial a c
  rcases out with fail | ⟨points,next,_⟩
  · exact ⟨_,z,t,h.weaken (by unfold validationBudget;omega),.inl fail⟩
  obtain ⟨g,u,v,second,result⟩ := IndexMark.check_pair level (ta + f.length) (tb + f.length)
    points h.left.active h.right.active next
  have k := h.join second
  rcases result with fail | ⟨indices,loc⟩
  · exact ⟨_,u,v,k.weaken (by unfold validationBudget;omega),.inl fail⟩
  obtain ⟨i,e,o,third,res⟩ := IndexLeg.check_pair level li ri
    (ta + (f ++ g).length) (tb + (f ++ g).length) points indices k.left.active k.right.active loc
  have l := k.join third
  rcases res with fail | ⟨checked,start⟩
  · exact ⟨_,e,o,l.weaken (by unfold validationBudget;omega),.inl fail⟩
  obtain ⟨j,p,w,fourth,stop⟩ := proof_pair level (ta + ((f ++ g) ++ i).length)
    (tb + ((f ++ g) ++ i).length) ⟨points,indices,checked⟩ l.left.active l.right.active start
  have m := l.join fourth
  rcases stop with fail | ⟨proofs,atCell⟩
  · exact ⟨_,p,w,m.weaken (by unfold validationBudget;omega),.inl fail⟩
  obtain ⟨_,r',d',fifth,last⟩ := cell_pair level (ta + (((f ++ g) ++ i) ++ j).length)
    (tb + (((f ++ g) ++ i) ++ j).length) ⟨points,indices,checked,proofs⟩ m.left.active m.right.active atCell
  refine ⟨_,r',d',m.join fifth,?_⟩
  rcases last with fail | ⟨cells,atHash⟩
  · exact .inl fail
  · exact .inr ⟨⟨points,indices,checked,proofs,cells⟩,atHash⟩

#print axioms proof_pair
#print axioms cell_pair
#print axioms pair
end ValidationRun
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

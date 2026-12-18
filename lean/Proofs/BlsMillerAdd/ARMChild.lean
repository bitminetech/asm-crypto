import Proofs.BlsMillerAdd.ARMChildResources
import Proofs.BlsG2Add.ARMCallFacts
import Proofs.BlsG2Add.ARMOriginal

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.BlsMiller (Layout Inputs PlanExecution)
open Crypto.BlsMiller.ARM64 (Path Trace sumAnchor lift_sum)
open Crypto.Poly1305 (Word)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)

namespace LinkedSum

open Crypto.BlsG2Add.ARM64 (Resources Invocation CallRoute SamePublic scopeAt initialPoint
  ReturnFacts layout clipped native_call call_events call_count call_platform stepsBound)

structure Route (base : Word) (s : State) (es : Trace) : Prop where
  record : ∃ (inv : Invocation base) (out : State), SamePublic s inv.cpu ∧ CallRoute inv out es

variable {base : Word} {s t : State} {es fs : Trace}

theorem Route.count (a : Route base s es) : es.length = stepsBound := by
  obtain ⟨_,_,_,run⟩ := a.record
  exact call_count run

theorem Route.public (a : Route base s es) (b : Route base t fs) (same : SamePublic s t) :
    es = fs := by
  obtain ⟨f,_,p,left⟩ := a.record
  obtain ⟨g,_,q,right⟩ := b.record
  exact call_events f g ⟨p.first.symm.trans (same.first.trans q.first),
    p.second.symm.trans (same.second.trans q.second),
    p.destination.symm.trans (same.destination.trans q.destination),
    p.stack.symm.trans (same.stack.trans q.stack),p.link.symm.trans (same.link.trans q.link)⟩ left right

structure Result (base : Word) (s out : State) (es : Trace) : Prop where
  path : Path true base s es out
  abi : ReturnFacts s out
  status : out.readReg64 .x0 = 0#64
  registers : RegisterFrame platform s out
  value : pointValue out.mem (BlsG2Add.ARM64.layout s).destination =
    BlsG2Add.reference (initialPoint s false) (initialPoint s true)
  frame : ∀ p, ¬(scopeAt (sumAnchor base) s).exclusive p → out.mem.cells p = s.mem.cells p
  route : Route (sumAnchor base) s es

theorem physical (c : Resources (sumAnchor base)) :
    ∃ out es, Result base c.cpu out es := by
  let call := clipped c
  have aligned : (sumAnchor base).toNat % 4 = 0 := by have := c.alignedBase; omega
  obtain ⟨u,es,path,trace,res⟩ := native_call call aligned
  have initial : call.cpu = view (scopeAt (sumAnchor base) c.cpu) c.cpu := rfl
  obtain ⟨out,raw,endpoint,frame⟩ := restore_linked_path path c.cpu initial
  have value := res.value
  have kept := call_platform trace
  have ret := res.caller
  have status := res.status
  rw [endpoint,initial] at value kept ret
  rw [endpoint] at status
  refine ⟨out,es,lift_sum rfl raw,⟨ret.returns,ret.stack,ret.live,ret.saved⟩,status,
    ⟨kept.regs,kept.vectors,kept.fpsr,kept.threadPointer⟩,?_,frame,⟨call,u,⟨rfl,rfl,rfl,rfl,rfl⟩,trace⟩⟩
  simpa only [initialPoint,pointValue,readPoint,BlsG2Add.ARM64.layout_view,readFp2,
    view_mem,readWords,restricted_read64] using value

end LinkedSum

theorem SumSite.run {base : Word} {l : Layout} {own : Nat} {child : State}
    (a : SumSite base l own child) {m n : Arm64.Memory}
    (steps : PlanExecution l stages m n) (h : Inputs l m) (stage : Staged l n child.mem) :
    ∃ out es, LinkedSum.Result base child out es :=
  LinkedSum.physical (a.resources steps h stage)

#print axioms LinkedSum.Route.count
#print axioms LinkedSum.Route.public
#print axioms LinkedSum.physical
#print axioms SumSite.run

end Crypto.BlsMillerAdd.ARM64

import Proofs.KzgInterpolate.ARMRoute
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI observedAccessEvent)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents)
open Crypto.HMACSHA256 (BorrowedNative)

structure Returned (base : Word) (s out : State) : Prop where
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  status : out.readReg64 .x0 = 0
  abi : ModeledCPUABI s out
  value : Complete (poly s) (table s) (shiftInput s) (inverseSlot s) s.mem out.mem
  frame : ∀ p, (fullScope base s).protected p → ¬(fullScope base s).exclusive p → out.mem.cells p = s.mem.cells p

variable {base : Word} {c : FullCall base} {e : Context c}
  {pre inv scale : List InstructionObservation} {out : State} (r : Route c e pre inv scale out)

include r in
theorem Route.safe : Returned base c.cpu out ∧
    ∀ x ∈ traceOf base c.cpu pre inv scale, CallAccess (fullScope base c.cpu) (observedAccessEvent x) := by
  have abi := r.shift.result.abi
  have reg : FixedCPU r.w r.z := ⟨congrFun abi.nonvolatile 0,abi.vectors,abi.fpsr,abi.threadPointer⟩
  have fixed := r.early.safe.2.1.platform.trans (r.first.platform.trans (r.inverse.platform.trans
    (r.second.platform.trans (reg.trans r.last.platform))))
  refine ⟨⟨r.last.pc,r.last.live,r.last.status.trans r.shift.result.zero,
    ⟨finish_nonvolatile r.last fixed,r.last.stack,fixed.vectors,fixed.fpsr,fixed.tls⟩,?_,?_⟩,?_⟩
  · apply r.b.h.inputs.finish (r.shift.shifted r.b) c.ready.polyValid c.ready.tableValid
      (c.ready.fixedValid _ factor_listed) (by rfl)
    · exact fun p h => (r.last.cells p (.inr (.inr (.inr h)))).symm
    intro p hit
    have held : (scope base c.cpu).protected p := hit.elim (fun h => .inr (.inr (.inl h))) slot_held
    refine (r.last.cells p held).symm.trans (r.shift.keep r.b p held ?_ ?_)
    · intro st
      have k := r.b.h.stack_inside c.ready p st
      exact hit.elim (fun h => c.ready.stackTable p ⟨k,h⟩)
        (fun h => c.ready.stackFixed _ factor_listed p ⟨k,h⟩)
    · intro data
      exact hit.elim (fun h => c.ready.tablePoly p ⟨h,data⟩)
        (fun h => c.ready.polyFixed _ factor_listed p ⟨data,h⟩)
  · intro p h free
    obtain ⟨held,away⟩ := h.resolve_right free
    have static := (static_or_slot held).resolve_right away
    exact (r.last.cells p (.inl held)).symm.trans ((r.shift.keep r.b p (.inl held)
      (fun st => free (.inl (.inl (r.b.h.stack_inside c.ready p st))))
      (fun data => free (.inl (.inr (.inr data))))).trans
        ((r.second.cells p (.inl held)).trans (r.inverse.fixed r.a static)))
  · intro x member
    simp only [traceOf,List.mem_append] at member
    rcases member with ((((early | first) | inverse) | second) | shift) | last
    · exact promoted_access (r.early.safe.2.2 x early)
    · exact promoted_access (r.first.access x first)
    · exact r.inverse.access x inverse
    · exact promoted_access (r.second.access x second)
    · exact promoted_access (r.shift.access x shift)
    · exact promoted_access (r.last.safe x last)

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := FullCall
  Environment := Context
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => fullScope base c.cpu
  accesses x := [observedAccessEvent x]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := fun {base} c => Returned base c.cpu
  stepBound _ := limit
  scheduled := Native
  costed := fun {_} c env profile trace out cost => Native c env trace out ∧ cost = (trace.map profile).sum
  samePublic := fun {_} a b => PublicCall a.toCall b.toCall

namespace kzg_interpolate
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,_,ran,_,bound⟩ := paired env env ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨pre,inv,scale,rfl,⟨r⟩⟩ := ran
    exact ⟨out,_,⟨pre,inv,scale,rfl,⟨r⟩⟩,bound,r.safe.1,fun item hit access member =>
      (List.mem_singleton.mp member).symm ▸ r.safe.2 item hit⟩
  · intro base a b envA envB shared profile
    obtain ⟨trace,x,y,left,right,_⟩ := paired envA envB shared
    exact ⟨x,y,trace,(trace.map profile).sum,⟨left,rfl⟩,⟨right,rfl⟩⟩
#print axioms equal
end kzg_interpolate
end Crypto.Kzg.Interpolate.ARM64

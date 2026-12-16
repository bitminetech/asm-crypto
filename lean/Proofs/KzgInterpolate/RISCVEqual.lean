import Proofs.KzgInterpolate.RISCVRoute
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Width Access memoryEvent MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard SystemRegistersAgree)
open Crypto.Kzg.Domain.Qualified.Borrowing (read_byte_of_cell write_byte_of_cell)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
attribute [local irreducible] Crypto.Kzg.FrPow.RISCV64.serial

open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256 (BorrowedNative)
structure Returned (base : Addr) (s out : CPU) : Prop where
  value : Complete (poly s) (table s) (shiftInput s) (inverseSlot s) s.mem out.mem
  status : out.reg 10#5 = 0
  link : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  fixedRegisters : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  unchanged : ∀ p, (fullScope base s).protected p → ¬(fullScope base s).exclusive p → out.mem.cells p = s.mem.cells p

variable {base : Addr} {c : FullCall base} {e : FullEnvironment base c.cpu}
  {pre inv scale trace : List (List Access)} {out : CPU}

theorem Route.safe (r : Route c e pre inv scale out) : Returned base c.cpu out ∧
    ∀ x ∈ traceOf base c.cpu pre inv scale, ∀ a ∈ x, CallAccess (fullScope base c.cpu) (memoryEvent a) := by
  refine ⟨⟨?_,r.last.status,r.last.link,r.last.stack,r.last.saved,?_,?_⟩,?_⟩
  · apply r.b.h.inputs.finish (r.shift.shifted r.b) c.ready.polyValid c.ready.tableValid
      (c.ready.poolValid _ factor_listed) (by rfl)
    · exact fun p h => r.last.cells p (.inr (.inr (.inr h)))
    intro p hit
    have held : (scope base c.cpu).protected p := hit.elim (fun h => .inr (.inr (.inl h))) slot_held
    refine (r.last.cells p held).trans (r.shift.keep r.b p held ?_ ?_)
    · intro st
      have k := r.b.h.stack_inside c.ready p st
      exact hit.elim (fun h => c.ready.stackTable p ⟨k,h⟩)
        (fun h => c.ready.stackFixed p k (.inr (.inr (.inr ⟨_,factor_listed,h⟩))))
    · intro data
      exact hit.elim (fun h => c.ready.tablePoly p ⟨h,data⟩)
        (fun h => c.ready.polyFixed p data (.inr (.inr (.inr ⟨_,factor_listed,h⟩))))
  · intro i h
    have kept : r.v.reg i = r.u.reg i := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact r.inverse.gp
      · exact r.inverse.tp
    exact (r.last.fixedRegs i h).trans ((r.shift.fixed i h).trans ((r.second.fixed i h).trans
      (kept.trans ((r.first.fixed i h).trans (r.early.safe.1.fixedRegisters i h)))))
  · intro p h free
    obtain ⟨held,away⟩ := h.resolve_right free
    have static := (static_or_slot held).resolve_right away
    exact (r.last.cells p (.inl held)).trans ((r.shift.keep r.b p (.inl held)
      (fun st => free (.inl (.inl (r.b.h.stack_inside c.ready p st))))
      (fun data => free (.inl (.inr (.inr data))))).trans
        ((r.second.cells p (.inl held)).trans (r.inverse.fixed r.a static)))
  · intro x member a ha
    simp only [traceOf,List.mem_append] at member
    rcases member with ((((early | first) | inverse) | second) | shift) | last
    · exact promoted_access (r.early.safe.2 x early a ha)
    · exact promoted_access (r.first.accesses x first a ha)
    · exact r.inverse.access x inverse a ha
    · exact promoted_access (r.second.accesses x second a ha)
    · exact promoted_access (r.shift.access x shift a ha)
    · exact promoted_access (r.last.accesses x last a ha)

def Execution {base : Addr} (c : FullCall base) (e : FullEnvironment base c.cpu)
    (trace : List (List Access)) (out : CPU) :=
  ∃ (pre inv scale : List (List Access)) (mid u v w z : CPU) (m i j k l final : Machine),
    trace = traceOf base c.cpu pre inv scale ∧
    SailExecution c.toCall e.toEnvironment pre m mid ∧
    SailWrapper e.schedule pre.length m mid (invertTrace base) i u ∧
    FrPow.RISCV64.SailRun e.expanded (pre.length + 5) i u inv j v ∧
    SailWrapper e.schedule (pre.length + 5 + inv.length) j v (shiftTrace base) k w ∧
    ShiftVals.RISCV64.NativeExecution e.schedule (pre.length + 5 + inv.length + 7) k w scale l z ∧
    SailWrapper e.schedule (pre.length + 5 + inv.length + 7 + scale.length) l z (exitTrace base c.cpu) final out ∧
    StateAgrees final out ∧ SystemRegistersAgree e.machine final

theorem Native.positive (run : Native c e trace out) : Execution c e trace out := by
  obtain ⟨pre,inv,scale,rfl,⟨r⟩⟩ := run
  exact ⟨pre,inv,scale,r.mid,r.u,r.v,r.w,r.z,r.m,r.i,r.j,r.k,r.l,r.final,rfl,r.sail,r.first.ran,
    r.inverse.path,r.second.ran,r.shift.path,r.last.ran,r.last.alive,r.stable.trans (r.first.system.trans
      (r.inverse.system.trans (r.second.system.trans (r.shift.system.trans r.last.system))))⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := FullCall
  Environment := fun {base} c => FullEnvironment base c.cpu
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => fullScope base c.cpu
  accesses x := x.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := promoted_environment (env.permitted tick state)
    (env.privacy tick state) (fun _ h => slot_held h)
  result := fun {base} c => Returned base c.cpu
  stepBound _ := limit stepBound
  scheduled := fun {_} c env trace out => Execution c env trace out
  costed := fun {_} c env profile trace out cost => Execution c env trace out ∧ cost = (trace.map profile).sum
  samePublic := fun {_} a b => PublicCall a.toCall b.toCall

namespace kzg_interpolate
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨pre,mid,path,bound⟩ := executable call.toCall env.toEnvironment
    obtain ⟨trace,out,_,ran,_,cost⟩ := paired (a := call) (b := call) (x := env) (y := env)
      ⟨rfl,rfl,rfl,rfl,rfl⟩ path path
    have size : trace.length ≤ limit stepBound := by
      refine cost.trans ?_
      unfold limit
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right bound _) _) _) _) _
    have pos := ran.positive
    obtain ⟨before,inv,scale,rfl,⟨r⟩⟩ := ran
    refine ⟨out,_,pos,size,r.safe.1,fun e he a ha => ?_⟩
    obtain ⟨access,present,rfl⟩ := List.mem_map.mp ha
    exact r.safe.2 e he access present
  · intro base a b envA envB shared profile
    obtain ⟨pre,p,q,left,right⟩ := paired_scheduled (a := a.toCall) (b := b.toCall)
      envA.toEnvironment envB.toEnvironment shared
    obtain ⟨trace,outA,outB,l,r,_⟩ := paired (a := a) (b := b) (x := envA) (y := envB) shared left right
    exact ⟨outA,outB,trace,(trace.map profile).sum,⟨l.positive,rfl⟩,⟨r.positive,rfl⟩⟩
#print axioms equal
end kzg_interpolate
end Crypto.Kzg.Interpolate.RISCV64

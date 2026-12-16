import Proofs.KzgInterpolate.X86Route
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
namespace Crypto.Kzg.Interpolate.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform same_cell_of_read)
open Crypto.HMACSHA256 (BorrowedNative)

open Crypto.X86_64 (byteView)

structure Returned (profile : Profile) (base : Val) (s out : Cpu) : Prop where
  value : Complete (poly s) (table s) (shiftInput s) (inverseSlot s) (byteView s.mem) (byteView out.mem)
  status : out.regs.get .rax = 0
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : abiPlatform out = abiPlatform s
  unchanged : ∀ p, (fullScope profile base s).protected p → ¬(fullScope profile base s).exclusive p → out.mem.read p = s.mem.read p

theorem Route.safe {profile : Profile} {base : Val} {c : FullCall profile base}
    {e : FullEnvironment profile base c.cpu} {pre inv scale finish : List Event} {out : Cpu}
    (r : Route c e pre inv scale finish out) : Returned profile base c.cpu out ∧
    ∀ x ∈ traceOf profile base c.cpu pre inv scale finish,
      CallAccess (fullScope profile base c.cpu) (ReportedAccess x.1 x.2.1 x.2.2) := by
  have platform : abiPlatform r.z = abiPlatform r.w :=
    congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) r.shift.platform
  refine ⟨⟨?_,r.last.status,r.last.link,r.last.stack,r.last.live,r.last.saved,?_,?_⟩,?_⟩
  · apply r.b.h.inputs.finish (r.shift.shifted r.b) c.ready.polyValid c.ready.tableValid
      (c.ready.fixedValid _ factor_listed) (by rfl)
    · exact fun p h => same_cell_of_read (r.last.cells p (.inr (.inr (.inr h))))
    intro p hit
    have held : (scope profile base c.cpu).protected p := hit.elim (fun h => .inr (.inr (.inl h))) slot_held
    refine same_cell_of_read ((r.last.cells p held).trans (r.shift.keep r.b p held ?_ ?_))
    · intro st
      have k := r.b.h.stack_inside c.ready p st
      exact hit.elim (fun h => c.ready.frameTable p ⟨k,h⟩)
        (fun h => c.ready.frameFixed _ factor_listed p ⟨k,h⟩)
    · intro data
      exact hit.elim (fun h => c.ready.tablePoly p ⟨h,data⟩)
        (fun h => c.ready.polyFixed _ factor_listed p ⟨data,h⟩)
  · exact (abi_of_platform (scheduled_platform r.last.ran)).trans (platform.trans
      ((abi_of_platform (scheduled_platform r.second.ran)).trans (r.inverse.platform.trans
        ((abi_of_platform (scheduled_platform r.first.ran)).trans r.early.safe.1.platform))))
  · intro p h free
    obtain ⟨held,away⟩ := h.resolve_right free
    have static := (static_or_slot held).resolve_right away
    exact (r.last.cells p (.inl held)).trans ((r.shift.keep r.b p (.inl held)
      (fun st => free (.inl (.inl (r.b.h.stack_inside c.ready p st))))
      (fun data => free (.inl (.inr (.inr data))))).trans
        ((r.second.shared p held).trans (r.inverse.fixed r.a static)))
  · intro x member
    simp only [traceOf,List.mem_append] at member
    rcases member with ((((early | first) | inverse) | second) | shift) | last
    · exact promoted_access (r.early.safe.2 x early)
    · exact promoted_access (r.first.accesses x first)
    · exact r.inverse.access x inverse
    · exact promoted_access (r.second.accesses x second)
    · exact promoted_access (r.shift.access x shift)
    · exact promoted_access (r.last.accesses x last)

def specification (profile : Profile) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := FullCall profile
  Environment := fun {base} c => FullEnvironment profile base c.cpu
  Profile := fun _ => Event → Nat
  scope := fun {base} c => fullScope profile base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c => Returned profile base c.cpu
  stepBound _ := limit (stepBound profile)
  scheduled := fun {_} c env trace out => Native c env trace out
  costed := fun {_} c env profile trace out cost => Native c env trace out ∧ cost = (trace.map profile).sum
  samePublic := fun {_} a b => PublicCall a.toCall b.toCall

namespace kzg_interpolate
def requirements (profile : Profile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : Profile) : Stateless.Equal (requirements profile) := by
  refine (specification profile).equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨pre,mid,path,bound⟩ := Invocation.executable call.toCall (restrictEnv env)
    obtain ⟨trace,out,_,ran,_,cost⟩ := paired (a := call) (b := call) (x := env) (y := env)
      ⟨rfl,rfl,rfl,rfl,rfl⟩ path path
    have size : trace.length ≤ limit (stepBound profile) := by
      refine cost.trans ?_
      unfold limit
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right bound _) _) _) _) _
    obtain ⟨before,inv,scale,finish,rfl,⟨r⟩⟩ := ran
    exact ⟨out,_,⟨before,inv,scale,finish,rfl,⟨r⟩⟩,size,r.safe.1,fun item hit access member =>
      (List.mem_singleton.mp member).symm ▸ r.safe.2 item hit⟩
  · intro base a b envA envB shared profile
    obtain ⟨pre,p,q,left,right⟩ := paired_scheduled (a := a.toCall) (b := b.toCall)
      (restrictEnv envA) (restrictEnv envB) shared
    obtain ⟨trace,outA,outB,l,r,_⟩ := paired (a := a) (b := b) (x := envA) (y := envB) shared left right
    exact ⟨outA,outB,trace,(trace.map profile).sum,⟨l,rfl⟩,⟨r,rfl⟩⟩
#print axioms equal
end kzg_interpolate
end Crypto.Kzg.Interpolate.X86_64

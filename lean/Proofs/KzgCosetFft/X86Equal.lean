import Proofs.KzgCosetFft.X86Route
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.CosetFft.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.X86_64 (Event ReportedAccess)


open Crypto.Kzg.Fft (Request)
open Crypto.X86_64 (byteView)
open Crypto.Kzg.BatchInverse (words)
variable {profile : Profile} {base : Val} {a b : Call profile base} {env : Environment a.ready}
    {u x v y out : Cpu} {left right : Trace}
def joined (base : Val) (s : Cpu) (l r : Trace) :=
  initialTrace base s ++ l ++ secondTrace base s ++ r ++ finalTrace base s

def middleTick (base : Val) (s : Cpu) (l : Trace) :=
  (initialTrace base s).length + l.length

def secondTick (base : Val) (s : Cpu) (l : Trace) :=
  middleTick base s l + (secondTrace base s).length

inductive Scheduled (a : Call profile base) (env : Environment a.ready) : Trace → Cpu → Prop where
  | phases {u x v y out : Cpu} {l r : Trace}
      (first : Wrap (c := a.ready) env 0 a.cpu (initialTrace base a.cpu) u)
      (one : Native a.ready env (initialTrace base a.cpu).length u (!backward a.cpu) l x)
      (mid : Wrap (c := a.ready) env (middleTick base a.cpu l) x (secondTrace base a.cpu) v)
      (two : Native a.ready env (secondTick base a.cpu l) v (backward a.cpu) r y)
      (last : Wrap (c := a.ready) env (secondTick base a.cpu l + r.length) y (finalTrace base a.cpu) out) :
      Scheduled a env (joined base a.cpu l r) out

structure Verified (a : Call profile base) (env : Environment a.ready) (e : Trace) (out : Cpu) : Prop where
  execution : Scheduled a env e out
  result : Result profile base a.cpu out
  accesses : Allowed profile base a.cpu e
  limit : e.length ≤ stepBound a.cpu

theorem complete (first : Wrap (c := a.ready) env 0 a.cpu (initialTrace base a.cpu) u)
    (start : Prepared profile base a.cpu u (!backward a.cpu))
    (data : SameData (args a.cpu) (byteView a.cpu.mem) (byteView u.mem))
    (one : Pass a.ready env (initialTrace base a.cpu).length u (!backward a.cpu) left x)
    (mid : Wrap (c := a.ready) env (middleTick base a.cpu left) x (secondTrace base a.cpu) v)
    (second : Prepared profile base a.cpu v (backward a.cpu))
    (between : SameData (args a.cpu) (byteView x.mem) (byteView v.mem))
    (two : Pass a.ready env (secondTick base a.cpu left) v (backward a.cpu) right y) :
    ∃ out, Verified a env (joined base a.cpu left right) out := by
  obtain ⟨out,last,exit,d⟩ := finish two
  refine ⟨out,.phases first one.native mid two.native last,⟨exit,?_⟩,?_,cost base a.cpu _ _ one.cost two.cost⟩
  · exact composed a.ready.valid data one.result.changed between two.result.changed d start.stable.shared second.stable.shared
  · intro e he
    simp only [joined,List.mem_append] at he
    rcases he with (((h | h) | h) | h) | h
    · exact first.access _ h
    · exact one.access _ h
    · exact mid.access _ h
    · exact two.access _ h
    · exact last.access _ h

theorem PublicCall.joined_eq (h : PublicCall a b) (l r : Trace) :
    joined base a.cpu l r = joined base b.cpu l r := by
  have flag : a.cpu.regs.get .rcx = b.cpu.regs.get .rcx := congrArg Request.flag h.request
  have endingEq : ending base a.cpu = ending base b.cpu :=
    Crypto.Kzg.FrPow.X86_64.return_public (s := endState base a.cpu) (t := endState base b.cpu)
      8#64 rfl rfl rfl (by simp [endState,h.stack])
  simp only [joined,initialTrace,secondTrace,finalTrace,prologue,h.dir,flag,h.stack,a.ready.pc,b.ready.pc,endingEq]

theorem paired_scheduled (ea : Environment a.ready) (eb : Environment b.ready) (h : PublicCall a b) :
    ∃ trace x y, Verified a ea trace x ∧ Verified b eb trace y := by
  obtain ⟨u,first,p,data⟩ := start a.ready ea a.image a.shift
  obtain ⟨u',first',p',data'⟩ := start b.ready eb b.image b.shift
  have q : Prepared profile base b.cpu u' (!backward a.cpu) := by rw [h.dir];exact p'
  obtain ⟨x,x',l,one,one'⟩ := pair_pass ea eb h
    (initialTrace base a.cpu).length (initialTrace base b.cpu).length p q
  rw [h.dir] at one'
  obtain ⟨v,mid,t,between⟩ := next one a.image a.shift
  obtain ⟨v',mid',t',between'⟩ := next one' b.image b.shift
  have g : Prepared profile base b.cpu v' (backward a.cpu) := by rw [h.dir];exact t'
  obtain ⟨y,y',r,two,two'⟩ := pair_pass ea eb h (secondTick base a.cpu l) (secondTick base b.cpu l) t g
  rw [h.dir] at two'
  obtain ⟨out,done⟩ := complete first p data one mid t between two
  obtain ⟨out',done'⟩ := complete first' p' data' one' mid' t' between' two'
  rw [h.joined_eq] at done
  exact ⟨_,_,_,done,done'⟩

def specification (profile : Profile) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call profile
  Environment := fun {_} c => Environment c.ready
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope profile base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c => Result profile base c.cpu
  stepBound c := stepBound c.cpu
  scheduled := fun {_} c env trace out => Scheduled c env trace out
  costed := fun {_} c env profile trace out cost => Scheduled c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_coset_fft

def requirements (profile : Profile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : Profile) : Stateless.Equal (requirements profile) := by
  refine (specification profile).equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,_,ran,_⟩ := paired_scheduled env env ⟨rfl,rfl,rfl⟩
    exact ⟨out,trace,ran.execution,ran.limit,ran.result,fun item hit access member =>
      (List.mem_singleton.mp member).symm ▸ ran.accesses item hit⟩
  · intro base a b envA envB shared profile
    obtain ⟨trace,x,y,left,right⟩ := paired_scheduled envA envB shared
    exact ⟨x,y,trace,(trace.map profile).sum,⟨left.execution,rfl⟩,⟨right.execution,rfl⟩⟩

#print axioms equal
end kzg_coset_fft
end Crypto.Kzg.CosetFft.X86_64

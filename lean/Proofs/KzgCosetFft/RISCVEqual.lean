import Proofs.KzgCosetFft.RISCVRoute
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.CosetFft.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Access memoryEvent)


open Crypto.Kzg.Fft (Request)
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.BatchInverse (words)

set_option maxHeartbeats 2300000
set_option maxRecDepth 15000
variable {base : Addr} {a b : Call base} {env : Environment base a.cpu} {u x v y out : CPU}
    {left right : Trace} {mu mx mv my : Machine}

def joined (base : Addr) (s : CPU) (l r : Trace) :=
  initialTrace base s ++ l ++ secondTrace base s ++ r ++ finalTrace base s

def middleTick (base : Addr) (s : CPU) (l : Trace) :=
  (initialTrace base s).length + l.length

def secondTick (base : Addr) (s : CPU) (l : Trace) :=
  middleTick base s l + (secondTrace base s).length


theorem Wrap.path {s : CPU} {schedule : Environment base s} {m n : Machine} {tick : Nat}
    {events : Trace} (h : Wrap schedule tick m u events n out) :
    SailWrapper schedule.schedule tick m u events n out := by
  induction h with
  | one step => exact step.path
  | join _ _ first second => exact OpSchedule.append first second

def SailExecution (a : Call base) (env : Environment base a.cpu) (trace : Trace) (out : CPU) : Prop :=
  ∃ (u x v y : CPU) (mu mx mv my last : Machine) (l r : Trace),
    trace = joined base a.cpu l r ∧
    SailWrapper env.schedule 0 env.machine a.cpu (initialTrace base a.cpu) mu u ∧
    Native env (initialTrace base a.cpu).length mu u (!backward a.cpu) l mx x ∧
    SailWrapper env.schedule (middleTick base a.cpu l) mx x (secondTrace base a.cpu) mv v ∧
    Native env (secondTick base a.cpu l) mv v (backward a.cpu) r my y ∧
    SailWrapper env.schedule (secondTick base a.cpu l + r.length) my y (finalTrace base a.cpu) last out ∧
    StateAgrees last out ∧ SystemRegistersAgree env.machine last

structure Verified (a : Call base) (env : Environment base a.cpu) (e : Trace) (out : CPU) : Prop where
  execution : SailExecution a env e out
  result : Result base a.cpu out
  accesses : Allowed base a.cpu e
  limit : e.length ≤ stepBound a.cpu

theorem complete (first : Wrap env 0 env.machine a.cpu (initialTrace base a.cpu) mu u)
    (start : Prepared base a.cpu u (!backward a.cpu))
    (data : SameData (args a.cpu) a.cpu.mem u.mem)
    (one : Pass env (initialTrace base a.cpu).length mu u (!backward a.cpu) left mx x)
    (mid : Wrap env (middleTick base a.cpu left) mx x (secondTrace base a.cpu) mv v)
    (second : Prepared base a.cpu v (backward a.cpu))
    (between : SameData (args a.cpu) x.mem v.mem)
    (two : Pass env (secondTick base a.cpu left) mv v (backward a.cpu) right my y) :
    ∃ out, Verified a env (joined base a.cpu left right) out := by
  have sys := ((first.system.trans one.system).trans mid.system).trans two.system
  obtain ⟨final,out,last,exit,d⟩ := finish a.ready two (env.board.of_system sys)
  refine ⟨out,⟨u,x,v,y,mu,mx,mv,my,final,left,right,rfl,
    first.path,one.native,mid.path,two.native,last.path,last.state,
    sys.trans last.system⟩,⟨exit,?_⟩,?_,cost base a.cpu _ _ one.cost two.cost⟩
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

  have flag : a.cpu.reg 13#5 = b.cpu.reg 13#5 := congrArg Request.flag h.request
  simp only [joined,initialTrace,secondTrace,finalTrace,prologue,first_trace,ending,h.dir,flag,
    h.stack,a.ready.pc,b.ready.pc]

theorem paired_scheduled (ea : Environment base a.cpu) (eb : Environment base b.cpu) (h : PublicCall a b) :
    ∃ trace x y, Verified a ea trace x ∧ Verified b eb trace y := by
  obtain ⟨i,u,first,p,data⟩ := start a.ready ea
  obtain ⟨i',u',first',p',data'⟩ := start b.ready eb
  have q : Prepared base b.cpu u' (!backward a.cpu) := by rw [h.dir];exact p'
  obtain ⟨x,x',j,j',l,one,one'⟩ := pair_pass ea eb h
    (ea.board.of_system first.system) (eb.board.of_system first'.system) first.state first'.state
    (initialTrace base a.cpu).length (initialTrace base b.cpu).length p q
  rw [h.dir] at one'
  have s1 := first.system.trans one.system
  have s2 := first'.system.trans one'.system
  obtain ⟨k,v,mid,t,between⟩ := next a.ready one (ea.board.of_system s1)
  obtain ⟨k',v',mid',t',between'⟩ := next b.ready one' (eb.board.of_system s2)
  have g : Prepared base b.cpu v' (backward a.cpu) := by rw [h.dir];exact t'
  obtain ⟨y,y',_,_,r,two,two'⟩ := pair_pass ea eb h
    (ea.board.of_system (s1.trans mid.system)) (eb.board.of_system (s2.trans mid'.system)) mid.state mid'.state
    (secondTick base a.cpu l) (secondTick base b.cpu l) t g
  rw [h.dir] at two'
  obtain ⟨out,done⟩ := complete first p data one mid t between two
  obtain ⟨out',done'⟩ := complete first' p' data' one' mid' t' between' two'
  rw [h.joined_eq] at done
  exact ⟨_,_,_,done,done'⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := fun {base} c => Environment base c.cpu
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c => Result base c.cpu
  stepBound c := stepBound c.cpu
  scheduled := fun {_} c env trace out => SailExecution c env trace out
  costed := fun {_} c env profile trace out cost => SailExecution c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_coset_fft

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,_,ran,_⟩ := paired_scheduled env env ⟨rfl,rfl,rfl⟩
    refine ⟨out,trace,ran.execution,ran.limit,ran.result,fun e he a ha => ?_⟩
    obtain ⟨access,present,rfl⟩ := List.mem_map.mp ha
    exact ran.accesses e he access present
  · intro base a b envA envB shared profile
    obtain ⟨trace,x,y,left,right⟩ := paired_scheduled envA envB shared
    exact ⟨x,y,trace,(trace.map profile).sum,⟨left.execution,rfl⟩,⟨right.execution,rfl⟩⟩

#print axioms equal
end kzg_coset_fft
end Crypto.Kzg.CosetFft.RISCV64

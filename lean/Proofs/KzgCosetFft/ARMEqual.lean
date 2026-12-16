import Proofs.KzgCosetFft.ARMRoute
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.CosetFft.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (CPUProjection InstructionObservation ModeledCPUABI observedAccessEvent
  nonvolatile read8_of_cell projection_read64)
open Crypto.KzgBitReversal (Index address address_in_arena)
open Crypto.HMACSHA256.ARM64 (savedRegister frameReturnEvents)
open Crypto.HMACSHA256 (BorrowedNative)


open Crypto.Kzg.Fft (Request)
variable {base : Word} {a b : Call base} {env : Ambient a} {u x v y out : State} {left right : Trace}

def joined (base : Word) (s : State) (l r : Trace) :=
  initialTrace base s ++ l ++ secondTrace base s ++ r ++ finalTrace base s

def middleTick (base : Word) (s : State) (l : Trace) :=
  (initialTrace base s).length + l.length

def secondTick (base : Word) (s : State) (l : Trace) :=
  middleTick base s l + (secondTrace base s).length

inductive Scheduled (a : Call base) (env : Ambient a) : Trace → State → Prop where
  | phases {u x v y out : State} {l r : Trace}
      (first : Wrap env.memory 0 a.cpu (initialTrace base a.cpu) u)
      (one : Native env.memory env.fpcr (initialTrace base a.cpu).length u (!backward a.cpu) l x)
      (mid : Wrap env.memory (middleTick base a.cpu l) x (secondTrace base a.cpu) v)
      (two : Native env.memory env.fpcr (secondTick base a.cpu l) v (backward a.cpu) r y)
      (last : Wrap env.memory (secondTick base a.cpu l + r.length) y (finalTrace base a.cpu) out) :
      Scheduled a env (joined base a.cpu l r) out

structure Verified (a : Call base) (env : Ambient a) (e : Trace) (out : State) : Prop where
  execution : Scheduled a env e out
  result : Result base a.cpu out
  accesses : Allowed base a.cpu e
  limit : e.length ≤ stepBound a.cpu

theorem complete (first : Wrap env.memory 0 a.cpu (initialTrace base a.cpu) u)
    (start : Prepared base a.cpu u (!backward a.cpu))
    (data : SameData (args a.cpu) a.cpu.mem u.mem)
    (one : Pass env.memory env.fpcr (initialTrace base a.cpu).length u (!backward a.cpu) left x)
    (mid : Wrap env.memory (middleTick base a.cpu left) x (secondTrace base a.cpu) v)
    (second : Prepared base a.cpu v (backward a.cpu))
    (between : SameData (args a.cpu) x.mem v.mem)
    (two : Pass env.memory env.fpcr (secondTick base a.cpu left) v (backward a.cpu) right y) :
    ∃ out, Verified a env (joined base a.cpu left right) out := by
  obtain ⟨out,last,exit,d⟩ := finish a.ready two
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
  have flag : a.cpu.readReg64 .x3 = b.cpu.readReg64 .x3 := congrArg Request.flag h.request
  simp only [joined,initialTrace,secondTrace,finalTrace,ending,localStack,h.dir,flag,h.stack,h.link]

theorem paired_scheduled (ea : Ambient a) (eb : Ambient b) (h : PublicCall a b) :
    ∃ trace x y, Verified a ea trace x ∧ Verified b eb trace y := by
  obtain ⟨u,first,p,data⟩ := start a.ready ea.memory
  obtain ⟨u',first',p',data'⟩ := start b.ready eb.memory
  have q : Prepared base b.cpu u' (!backward a.cpu) := by rw [h.dir];exact p'
  obtain ⟨x,x',l,one,one'⟩ := pair_pass ea eb h
    (initialTrace base a.cpu).length (initialTrace base b.cpu).length p q
  rw [h.dir] at one'
  obtain ⟨v,mid,t,between⟩ := next a.ready one
  obtain ⟨v',mid',t',between'⟩ := next b.ready one'
  have g : Prepared base b.cpu v' (backward a.cpu) := by rw [h.dir];exact t'
  obtain ⟨y,y',r,two,two'⟩ := pair_pass ea eb h (secondTick base a.cpu l) (secondTick base b.cpu l) t g
  rw [h.dir] at two'
  obtain ⟨out,done⟩ := complete first p data one mid t between two
  obtain ⟨out',done'⟩ := complete first' p' data' one' mid' t' between' two'
  rw [h.joined_eq] at done
  exact ⟨_,_,_,done,done'⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Ambient
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := fun {base} c => Result base c.cpu
  stepBound c := stepBound c.cpu
  scheduled := fun {_} c env trace out => Scheduled c env trace out
  costed := fun {_} c env profile trace out cost => Scheduled c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_coset_fft

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,_,ran,_⟩ := paired_scheduled env env ⟨rfl,rfl,rfl⟩
    exact ⟨out,trace,ran.execution,ran.limit,ran.result,fun item hit access member =>
      (List.mem_singleton.mp member).symm ▸ ran.accesses item hit⟩
  · intro base a b envA envB shared profile
    obtain ⟨trace,x,y,left,right⟩ := paired_scheduled envA envB shared
    exact ⟨x,y,trace,(trace.map profile).sum,⟨left.execution,rfl⟩,⟨right.execution,rfl⟩⟩

#print axioms equal
end kzg_coset_fft
end Crypto.Kzg.CosetFft.ARM64

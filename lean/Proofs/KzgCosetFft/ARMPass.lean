import Proofs.KzgCosetFft.ARMStart
import Proofs.KzgCosetFft.Composition

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
namespace Crypto.Kzg.CosetFft.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_readable schedule_permissions)
open Crypto.Kzg.Fft (Canonical)
open Crypto.ARM64.Linked (LinkedExecution)


open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.Kzg.BatchInverse (words)

structure Call (base : Word) where
  cpu : State
  ready : Invocation base cpu
  image : FftImage base cpu
  shift : ShiftImage base cpu

structure PublicCall {base : Word} (a b : Call base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  request : args a.cpu = args b.cpu
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

structure Ambient {base : Word} (c : Call base) where
  memory : Environment base c.cpu
  fpcr : BitVec 32

abbrev Trace := List InstructionObservation
variable {base : Word} {s u v out : State} {tick : Nat} {env : Environment base s}
    {events : Trace} {sh : Bool} {c : Invocation base s} {m : BitVec 32}

inductive Wrap {base : Word} {s : State} (env : Environment base s) :
    Nat → State → Trace → State → Prop where
  | one {n u e v} (step : Step env n u e v) : Wrap env n u e v
  | join {n u e v f w} (first : Wrap env n u e v) (second : Wrap env (n + e.length) v f w) :
      Wrap env n u (e ++ f) w

theorem Wrap.access (h : Wrap env tick u events out) : Allowed base s events := by
  induction h with
  | one step => exact step.access
  | join _ _ left right =>
    intro e he
    exact (List.mem_append.mp he).elim (left e) (right e)

def bound (s : State) (sh : Bool) :=
  if sh then ShiftVals.ARM64.instructionBound (args s).n else Fft.ARM64.instructionBound (degree s)

def link (base : Word) (s : State) (sh : Bool) :=
  if sh then base + (if backward s then 104#64 else 60#64)
  else base + (if backward s then 88#64 else 80#64)

structure Returned (base : Word) (s u out : State) (sh : Bool) : Prop where
  stable : Stable base s out
  copies : Copies s out
  pc : out.pc = link base s sh
  zero : out.readReg64 .x0 = 0
  changed : Change (args s) sh u.mem out.mem

def Native (env : Environment base s) (m : BitVec 32) (tick : Nat) (u : State) (sh : Bool)
    (events : Trace) (out : State) : Prop :=
  if sh then
    FramedSchedule (ShiftVals.ARM64.imageAt (shiftBase base)) env modelStep (modelEnvironment env)
      tick ⟨u,m⟩ events ⟨out,m⟩
  else
    Fft.ARM64.FramedSchedule (Fft.ARM64.imageAt (fftBase base)) env Fft.ARM64.modelStep
      (Fft.ARM64.modelEnvironment env) tick ⟨u,m⟩ events ⟨out,m⟩

structure Pass (env : Environment base s) (m : BitVec 32) (tick : Nat) (u : State) (sh : Bool)
    (events : Trace) (out : State) : Prop where
  native : Native env m tick u sh events out
  result : Returned base s u out sh
  access : Allowed base s events
  cost : events.length ≤ bound s sh

theorem Shifting.pass (a : Shifting c env u tick m) (run : a.Run events out)
    (p : Prepared base s u true) (cost : events.length ≤ bound s true) :
    Pass env m tick u true events out := by
  have ab := run.result.abi
  have keep (i : Fin 13) := congrFun ab.nonvolatile i
  have frozen : FixedCPU u out := ⟨keep 0,ab.vectors,ab.fpsr,ab.threadPointer⟩
  refine ⟨run.framed,⟨⟨ab.stack.trans p.stable.stack,run.result.live,p.stable.platform.trans frozen,?_,?_,?_,?_⟩,
    ⟨(keep 1).trans p.copies.vals,(keep 2).trans p.copies.count,(keep 3).trans p.copies.roots,
      (keep 4).trans p.copies.flag⟩,run.result.pc.trans a.h.link,run.result.zero,run.shifted a⟩,run.access,cost⟩
  · exact fun p' h => (run.saved a p' h).trans (p.stable.saved p' h)
  · exact fun _ l => run.fixed a l
  · exact fun p' h g => schedule_readable run.path p' h (p.stable.read p' h g)
  · exact fun p' h => (schedule_permissions run.path p' h).trans (p.stable.perm p' h)

theorem Launch.pass (a : Launch c env u tick m) (run : a.Run events out)
    (p : Prepared base s u false) (cost : events.length ≤ bound s false) :
    Pass env m tick u false events out := by
  have ab := run.result.platform
  have keep := run.result.saved
  have frozen : FixedCPU u out := ⟨ab.1,ab.2.1,ab.2.2.1,ab.2.2.2⟩
  obtain ⟨pc,stack,live,zero⟩ := run.returned a
  refine ⟨run.framed,⟨⟨stack,live,p.stable.platform.trans frozen,?_,?_,?_,?_⟩,
    ⟨(keep 2).trans p.copies.vals,(keep 3).trans p.copies.count,(keep 4).trans p.copies.roots,
      (keep 5).trans p.copies.flag⟩,pc,zero,run.output a⟩,run.access,cost⟩
  · exact fun p' h => (run.saved a p' h).trans (p.stable.saved p' h)
  · exact fun _ l => run.fixed a l
  · exact fun p' h g => schedule_readable run.path p' h (p.stable.read p' h g)
  · exact fun p' h => (schedule_permissions run.path p' h).trans (p.stable.perm p' h)

variable {a b : Call base}

theorem PublicCall.dir (h : PublicCall a b) : backward a.cpu = backward b.cpu :=
  congrArg Fft.Request.inverse h.request

theorem PublicCall.cost (h : PublicCall a b) (sh : Bool) : bound a.cpu sh = bound b.cpu sh := by
  have k : degree a.cpu = degree b.cpu := congrArg Fft.Request.k h.request
  rw [bound,bound,h.request,k]

theorem pair_pass (ea : Ambient a) (eb : Ambient b) (h : PublicCall a b)
    (n k : Nat) (p : Prepared base a.cpu u sh) (q : Prepared base b.cpu v sh) :
    ∃ x y obs, Pass ea.memory ea.fpcr n u sh obs x ∧ Pass eb.memory eb.fpcr k v sh obs y := by
  cases sh
  · let l : Launch a.ready ea.memory u n ea.fpcr := ⟨p.gate,a.image⟩
    let r : Launch b.ready eb.memory v k eb.fpcr := ⟨q.gate,b.image⟩
    have frame : fftFrame a.cpu = fftFrame b.cpu := by simp only [fftFrame,localStack,h.stack]
    obtain ⟨x,y,obs,left,right,cost⟩ := l.pair r frame h.request
    exact ⟨x,y,obs,l.pass left p cost,r.pass right q (by rw [← h.cost];exact cost)⟩
  · let l : Shifting a.ready ea.memory u n ea.fpcr := ⟨p.gate,a.shift⟩
    let r : Shifting b.ready eb.memory v k eb.fpcr := ⟨q.gate,b.shift⟩
    obtain ⟨x,y,obs,left,right,cost⟩ := l.pair r h.stack h.request
    exact ⟨x,y,obs,l.pass left p cost,r.pass right q (by rw [← h.cost];exact cost)⟩

end Crypto.Kzg.CosetFft.ARM64

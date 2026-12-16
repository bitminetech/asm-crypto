import Proofs.KzgCosetFft.X86Start
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
namespace Crypto.Kzg.CosetFft.X86_64
open Crypto.Kzg.Fft (Request)

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

structure Call (profile : Profile) (base : Val) where
  cpu : Cpu
  ready : Invocation profile base cpu
  image : FftImage ready
  shift : ShiftImage ready

structure PublicCall {profile : Profile} {base : Val} (a b : Call profile base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  request : args a.cpu = args b.cpu
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

variable {profile : Profile} {base : Val} {s u v out : Cpu} {tick : Nat} {c : Invocation profile base s}
    {env : Environment c} {events : Trace} {sh : Bool}


inductive Wrap {profile : Profile} {base : Val} {s : Cpu} {c : Invocation profile base s} (env : Environment c) :
    Nat → Cpu → Trace → Cpu → Prop where
  | one {n u e v} (step : Step (c := c) env n u e v) : Wrap (c := c) env n u e v
  | join {n u e v f w} (first : Wrap (c := c) env n u e v) (second : Wrap (c := c) env (n + e.length) v f w) :
      Wrap (c := c) env n u (e ++ f) w

theorem Wrap.access (h : Wrap (c := c) env tick u events out) : Allowed profile base s events := by
  induction h with
  | one step => exact step.access
  | join _ _ left right =>
    intro e he
    exact (List.mem_append.mp he).elim (left e) (right e)

def bound (s : Cpu) (sh : Bool) :=
  if sh then ShiftVals.X86_64.stepBound (args s).n else Fft.X86_64.instructionBound (degree s)

def link (base : Val) (s : Cpu) (sh : Bool) :=
  if sh then base + (if backward s then 88#64 else 46#64)
  else base + (if backward s then 70#64 else 63#64)

structure Returned (profile : Profile) (base : Val) (s u out : Cpu) (sh : Bool) : Prop where
  stable : Stable profile base s out
  copies : Copies s out
  pc : out.rip = link base s sh
  zero : out.regs.get .rax = 0
  changed : Change (args s) sh (byteView u.mem) (byteView out.mem)

  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64

def Native (c : Invocation profile base s) (env : Environment c) (tick : Nat) (u : Cpu) (sh : Bool)
    (events : Trace) (out : Cpu) : Prop :=
  if sh then ∃ a : Shifting c env u tick,
    ShiftVals.X86_64.LinkedSchedule (shiftBase base) a.child.borrowed.authority env tick u events out
  else ∃ a : Launch c env u tick,
    Fft.X86_64.Schedule a.fft.ctx.adx a.fft.ctx.base a.fft.ctx.auth env tick u events out

structure Pass (c : Invocation profile base s) (env : Environment c) (tick : Nat) (u : Cpu) (sh : Bool)
    (events : Trace) (out : Cpu) : Prop where
  native : Native c env tick u sh events out
  result : Returned profile base s u out sh
  access : Allowed profile base s events
  cost : events.length ≤ bound s sh

theorem Shifting.pass (a : Shifting c env u tick) (run : a.Run events out)
    (p : Prepared profile base s u true) (cost : events.length ≤ bound s true) :
    Pass c env tick u true events out := by
  have plat : abiPlatform out = abiPlatform u :=
    congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) run.platform
  have keep := ShiftVals.X86_64.Nested.Run.saved run
  refine ⟨⟨a,run.path⟩,⟨⟨run.live,plat.trans p.stable.platform,?_,?_⟩,
    ⟨(keep 0).trans p.copies.vals,(keep 1).trans p.copies.count,(keep 2).trans p.copies.roots,
      (keep 3).trans p.copies.flag⟩,run.pc.trans a.h.link,run.status,run.shifted a,?_⟩,run.access,cost⟩
  · exact fun p' h => (Shifting.Run.saved a run p' h).trans (p.stable.saved p' h)
  · exact fun _ l => run.fixed a l
  · apply run.stack.trans
    change u.regs.get .rsp + 8#64 = _
    rw [a.h.stack,childStack,show (64#64 : Val) = 56#64 + 8#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]

theorem Launch.pass (a : Launch c env u tick) (run : a.Run events out)
    (p : Prepared profile base s u false) (cost : events.length ≤ bound s false) :
    Pass c env tick u false events out := by
  have keep := run.result.saved
  obtain ⟨pc,stack,live,zero⟩ := run.returned a
  refine ⟨⟨a,run.path⟩,⟨⟨live,run.result.platform.trans p.stable.platform,?_,?_⟩,
    ⟨(keep 0).trans p.copies.vals,(keep 1).trans p.copies.count,(keep 2).trans p.copies.roots,
      (keep 3).trans p.copies.flag⟩,pc,zero,run.output a,stack⟩,run.access,cost⟩
  · exact fun p' h => (run.saved a p' h).trans (p.stable.saved p' h)
  · exact fun _ l => run.fixed a l
variable {a b : Call profile base}

theorem PublicCall.dir (h : PublicCall a b) : backward a.cpu = backward b.cpu :=
  congrArg Fft.Request.inverse h.request

theorem PublicCall.cost (h : PublicCall a b) (sh : Bool) : bound a.cpu sh = bound b.cpu sh := by
  have k : degree a.cpu = degree b.cpu := congrArg Fft.Request.k h.request
  rw [bound,bound,h.request,k]

theorem pair_pass (ea : Environment a.ready) (eb : Environment b.ready) (h : PublicCall a b)
    (n k : Nat) (p : Prepared profile base a.cpu u sh) (q : Prepared profile base b.cpu v sh) :
    ∃ x y obs, Pass a.ready ea n u sh obs x ∧ Pass b.ready eb k v sh obs y := by
  cases sh
  · let l : Launch a.ready ea u n := ⟨p.gate,a.image⟩
    let r : Launch b.ready eb v k := ⟨q.gate,b.image⟩
    have frame : fftFrame a.cpu = fftFrame b.cpu := by simp only [fftFrame,childStack,h.stack]
    obtain ⟨x,y,obs,left,right,cost⟩ := l.pair r frame h.request
    exact ⟨x,y,obs,l.pass left p cost,r.pass right q (by rw [← h.cost];exact cost)⟩
  · let l : Shifting a.ready ea u n := ⟨p.gate,a.shift⟩
    let r : Shifting b.ready eb v k := ⟨q.gate,b.shift⟩
    obtain ⟨x,y,obs,left,right,cost⟩ := l.pair r h.stack h.request
    exact ⟨x,y,obs,l.pass left p cost,r.pass right q (by rw [← h.cost];exact cost)⟩


end Crypto.Kzg.CosetFft.X86_64

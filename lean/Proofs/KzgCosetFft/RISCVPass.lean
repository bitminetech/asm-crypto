import Proofs.KzgCosetFft.RISCVStart
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.Kzg.Fft (Request)

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort

structure Call (base : Addr) where
  cpu : CPU
  ready : Invocation base cpu
  image : FftImage base cpu
  shift : ShiftImage base cpu

structure PublicCall {base : Addr} (a b : Call base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  request : args a.cpu = args b.cpu
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

variable {base : Addr} {s u v out : CPU} {tick : Nat} {c : Invocation base s}
    {env : Environment base s} {events : Trace} {sh : Bool} {m n : Machine}


inductive Wrap {base : Addr} {s : CPU} (env : Environment base s) :
    Nat → Machine → CPU → Trace → Machine → CPU → Prop where
  | one {t m u e n v} (step : Step env t m u e n v) : Wrap env t m u e n v
  | join {t m u e n v f l w} (first : Wrap env t m u e n v) (second : Wrap env (t + e.length) n v f l w) :
      Wrap env t m u (e ++ f) l w

theorem Wrap.access (h : Wrap env tick m u events n out) : Allowed base s events := by
  induction h with
  | one step => exact step.access
  | join _ _ left right =>
    intro e he
    exact (List.mem_append.mp he).elim (left e) (right e)

theorem Wrap.system (h : Wrap env tick m u events n out) : SystemRegistersAgree m n := by
  induction h with
  | one step => exact step.system
  | join _ _ left right => exact left.trans right

theorem Wrap.state (h : Wrap env tick m u events n out) : StateAgrees n out := by
  induction h with
  | one step => exact step.state
  | join _ _ _ right => exact right

def bound (s : CPU) (sh : Bool) :=
  if sh then ShiftVals.RISCV64.stepBound (args s).n else Fft.RISCV64.instructionBound (degree s)

def link (base : Addr) (s : CPU) (sh : Bool) :=
  if sh then base + (if backward s then 90#64 else 56#64)
  else base + (if backward s then 74#64 else 68#64)

structure Returned (base : Addr) (s u out : CPU) (sh : Bool) : Prop where
  stable : Stable base s out
  copies : Copies s out
  pc : out.pc = link base s sh
  zero : out.reg 10#5 = 0
  changed : Change (args s) sh u.mem out.mem

def Native (env : Environment base s) (tick : Nat) (m : Machine) (u : CPU) (sh : Bool)
    (events : Trace) (n : Machine) (out : CPU) : Prop :=
  if sh then ShiftVals.RISCV64.NativeExecution env.schedule tick m u events n out
  else Fft.RISCV64.SailRun u.pc env.schedule tick m u events n out ∧
    Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule tick m u events n out

structure Pass (env : Environment base s) (tick : Nat) (m : Machine) (u : CPU) (sh : Bool)
    (events : Trace) (n : Machine) (out : CPU) : Prop where
  native : Native env tick m u sh events n out
  result : Returned base s u out sh
  access : Allowed base s events
  cost : events.length ≤ bound s sh
  system : SystemRegistersAgree m n
  state : StateAgrees n out

theorem Shifting.pass (a : Shifting c env u tick m) (run : a.Run events n out)
    (p : Prepared base s u true) (cost : events.length ≤ bound s true) :
    Pass env tick m u true events n out := by
  have keep := ShiftVals.RISCV64.Nested.Run.saved run
  refine ⟨run.path,⟨⟨run.stack.trans p.stable.stack,
    (ShiftVals.RISCV64.Nested.Run.fixed run 3#5 (by decide)).trans p.stable.gp,(ShiftVals.RISCV64.Nested.Run.fixed run 4#5 (by decide)).trans p.stable.tp,?_,?_,?_⟩,
    ⟨(keep 2).trans p.copies.vals,(keep 3).trans p.copies.count,(keep 4).trans p.copies.roots,
      (keep 5).trans p.copies.flag⟩,run.pc.trans a.h.link,run.zero,run.shifted a⟩,run.access,cost,run.system,run.state⟩
  · exact fun p' h => (Shifting.Run.saved a run p' h).trans (p.stable.saved p' h)
  · exact Shifting.Run.fixed a run
  · exact fun i hi ok => shift_permissions (env := env) run.path i hi (p.stable.grants i hi ok)

theorem Launch.pass (a : Launch c env u tick m) (run : a.Run events out)
    (p : Prepared base s u false) (cost : events.length ≤ bound s false) :
    ∃ n, Pass env tick m u false events n out := by
  have keep := run.result.saved
  obtain ⟨pc,stack,zero⟩ := run.returned a
  obtain ⟨n,sail,retire,state,sys⟩ := run.path
  refine ⟨n,⟨sail,retire⟩,⟨⟨stack,run.result.gp.trans p.stable.gp,run.result.tp.trans p.stable.tp,?_,?_,?_⟩,
    ⟨(keep 2).trans p.copies.vals,(keep 3).trans p.copies.count,(keep 4).trans p.copies.roots,
      (keep 5).trans p.copies.flag⟩,pc,zero,run.output a⟩,run.access,cost,sys,state⟩
  · exact fun p' h => (run.saved a p' h).trans (p.stable.saved p' h)
  · exact Launch.Run.fixed a run
  · exact fun i hi ok => fft_permissions (env := env) sail i hi (p.stable.grants i hi ok)
variable {a b : Call base}

theorem PublicCall.dir (h : PublicCall a b) : backward a.cpu = backward b.cpu :=
  congrArg Fft.Request.inverse h.request

theorem PublicCall.cost (h : PublicCall a b) (sh : Bool) : bound a.cpu sh = bound b.cpu sh := by
  have k : degree a.cpu = degree b.cpu := congrArg Fft.Request.k h.request
  rw [bound,bound,h.request,k]


theorem pair_pass (ea : Environment base a.cpu) (eb : Environment base b.cpu) (h : PublicCall a b)
    {l r : Machine} (lb : ScalarBoard l) (rb : ScalarBoard r) (lv : StateAgrees l u) (rv : StateAgrees r v)
    (i j : Nat) (p : Prepared base a.cpu u sh) (q : Prepared base b.cpu v sh) :
    ∃ x y m n obs, Pass ea i l u sh obs m x ∧ Pass eb j r v sh obs n y := by
  cases sh
  · let f : Launch a.ready ea u i l := ⟨p.gate,a.image,lb,lv⟩
    let g : Launch b.ready eb v j r := ⟨q.gate,b.image,rb,rv⟩
    have frame : fftFrame a.cpu = fftFrame b.cpu := by simp only [fftFrame,h.stack]
    obtain ⟨x,y,obs,left,right,cost⟩ := f.pair g frame h.request
    obtain ⟨m,one⟩ := f.pass left p cost
    obtain ⟨n,two⟩ := g.pass right q (by rw [← h.cost];exact cost)
    exact ⟨x,y,m,n,obs,one,two⟩
  · let f : Shifting a.ready ea u i l := ⟨p.gate,a.shift,lb,lv⟩
    let g : Shifting b.ready eb v j r := ⟨q.gate,b.shift,rb,rv⟩
    obtain ⟨x,y,m,n,obs,left,right,cost⟩ := f.pair g h.stack h.request
    exact ⟨x,y,m,n,obs,f.pass left p cost,g.pass right q (by rw [← h.cost];exact cost)⟩

end Crypto.Kzg.CosetFft.RISCV64

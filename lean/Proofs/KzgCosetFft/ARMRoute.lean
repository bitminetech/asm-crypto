import Proofs.KzgCosetFft.ARMPass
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

private theorem finish_nonvolatile {base : Word} {s start out : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {obs : List InstructionObservation}
    (finished : FinishRun (state := start) c env tick obs out) (fixed : FixedCPU s out) :
    nonvolatile out = nonvolatile s := by
  funext i
  obtain ⟨i, bound⟩ := i
  interval_cases i
  · exact fixed.x18
  · exact finished.saved ⟨2, by decide⟩
  · exact finished.saved ⟨3, by decide⟩
  · exact finished.saved ⟨4, by decide⟩
  · exact finished.saved ⟨5, by decide⟩
  · exact finished.saved ⟨6, by decide⟩
  · exact finished.saved ⟨7, by decide⟩
  · exact finished.saved ⟨8, by decide⟩
  · exact finished.saved ⟨9, by decide⟩
  · exact finished.saved ⟨10, by decide⟩
  · exact finished.saved ⟨11, by decide⟩
  · exact finished.saved ⟨0, by decide⟩
  · exact finished.saved ⟨1, by decide⟩



open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (Request)
variable {base : Word} {s u v x y out : State} {env : Environment base s}
    {tick : Nat} {m : BitVec 32} {obs : Trace}

theorem start (c : Invocation base s) (env : Environment base s) :
    ∃ u, Wrap env 0 s (initialTrace base s) u ∧ Prepared base s u (!backward s) ∧
      SameData (args s) s.mem u.mem := by
  obtain ⟨w,run,h,cp,same,pc,req⟩ := c.dispatched env
  have data := (same.inputs c.valid c.inputs c.inputs.data h.shared).data
  unfold initialTrace
  cases dir : backward s
  · rw [dir] at pc
    obtain ⟨u,step,p,d⟩ := forward_prepare c env
      (0 + (dispatchTrace base s.sp (s.readReg64 .x3) false).length) h cp pc dir req data
    rw [dir] at run
    exact ⟨u,.join (.one run) (.one step),p,same.trans d⟩
  · rw [dir] at pc
    obtain ⟨u,step,p,d⟩ := inverse_prepare c env
      (0 + (dispatchTrace base s.sp (s.readReg64 .x3) true).length) h cp pc dir req data
    rw [dir] at run
    exact ⟨u,.join (.one run) (.one step),p,same.trans d⟩

theorem next (c : Invocation base s) (r : Pass env m tick u (!backward s) obs x) :
    ∃ v, Wrap env (tick + obs.length) x (secondTrace base s) v ∧ Prepared base s v (backward s) ∧
      SameData (args s) x.mem v.mem := by
  have h := r.result
  have pc := h.pc
  unfold link at pc
  unfold secondTrace
  cases dir : backward s
  · rw [dir] at pc
    obtain ⟨v,step,p,d⟩ := transform_prepare c env (tick + obs.length) h.stable h.copies pc dir h.changed.canonical
    exact ⟨v,.one step,p,d⟩
  · rw [dir] at pc
    obtain ⟨v,step,p,d⟩ := scale_prepare c env (tick + obs.length) h.stable h.copies pc dir h.changed.canonical
    exact ⟨v,.one step,p,d⟩

def ending (base : Word) (s : State) :=
  frameReturnEvents (base + 104#64) (localStack s) 96 (s.readReg64 .lr)

def finalTrace (base : Word) (s : State) :=
  if backward s then ending base s else skipTrace base (localStack s) ++ ending base s

structure Exit (base : Word) (s out : State) : Prop where
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  status : out.readReg64 .x0 = 0
  abi : ModeledCPUABI s out
  frame : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

theorem close (c : Invocation base s) (env : Environment base s) (tick : Nat) (h : Stable base s y)
    (pc : y.pc = base + 104#64) (zero : y.readReg64 .x0 = 0) :
    ∃ out, Wrap env tick y (ending base s) out ∧ Exit base s out ∧ SameData (args s) y.mem out.mem := by
  obtain ⟨out,trace,last⟩ := h.finish c env tick pc
  have frozen := h.platform.trans last.platform
  have step : Step env tick y trace out := ⟨last.scheduled,last.safe⟩
  refine ⟨out,.one (by unfold ending;rw [← last.trace];exact step),⟨last.pc,last.live,last.status.trans zero,
    ⟨finish_nonvolatile last frozen,last.stack,frozen.vectors,frozen.fpsr,frozen.tls⟩,?_⟩,?_⟩
  · rintro p (⟨r,l,hit⟩ | ex) outside
    · exact (last.cells p (.inl ⟨r,l,hit⟩)).symm.trans (h.fixed r l p hit)
    · contradiction
  · exact fun p hit => (last.cells p (.inr (.inr hit))).symm

theorem finish (c : Invocation base s) (r : Pass env m tick v (backward s) obs y) :
    ∃ out, Wrap env (tick + obs.length) y (finalTrace base s) out ∧ Exit base s out ∧
      SameData (args s) y.mem out.mem := by
  have h := r.result.stable
  have pc := r.result.pc
  unfold link at pc
  unfold finalTrace
  cases dir : backward s
  · rw [dir] at pc
    have site : y.pc = base + 80#64 := pc
    have serial := skip_path site (h.loaded c) h.live
    rw [skip_trace site,h.stack] at serial
    obtain ⟨after,run,proj,cells⟩ := move env (tick + obs.length) serial (skip_owned c _)
    obtain ⟨ha,same⟩ := h.through c run proj cells rfl rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
    obtain ⟨location,_,_,regs⟩ := project proj
    have zero : after.readReg64 .x0 = 0 := (regs _).trans r.result.zero
    obtain ⟨out,last,exit,d⟩ := close c env (tick + obs.length + (skipTrace base (localStack s)).length)
      ha location zero
    exact ⟨out,.join (.one run) last,exit,SameData.trans same d⟩
  · rw [dir] at pc
    exact close c env (tick + obs.length) h pc r.result.zero

structure Result (base : Word) (s out : State)  : Prop extends Exit base s out where
  value : words (poly s) out.mem 0 (args s).n = answer (args s) s.mem

def stepBound (s : State) := 28 + bound s (!backward s) + bound s (backward s)

theorem cost (base : Word) (s : State) (a b : Trace) (l : a.length ≤ bound s (!backward s))
    (r : b.length ≤ bound s (backward s)) :
    (initialTrace base s ++ a ++ secondTrace base s ++ b ++ finalTrace base s).length ≤ stepBound s := by
  have i : (initialTrace base s).length ≤ 15 := by
    unfold initialTrace
    cases backward s
    · change 15 ≤ 15;decide
    · change 14 ≤ 15;decide
  have j : (secondTrace base s).length ≤ 5 := by
    unfold secondTrace
    cases backward s
    · change 5 ≤ 5;decide
    · change 4 ≤ 5;decide
  have k : (finalTrace base s).length ≤ 8 := by
    unfold finalTrace
    cases backward s
    · change 8 ≤ 8;decide
    · change 7 ≤ 8;decide
  simp only [List.length_append,stepBound]
  omega

end Crypto.Kzg.CosetFft.ARM64

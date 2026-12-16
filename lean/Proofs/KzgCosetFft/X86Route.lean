import Proofs.KzgCosetFft.X86Pass
import Proofs.KzgCosetFft.X86Finish
import Proofs.KzgFrPow.X86Equal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
namespace Crypto.Kzg.CosetFft.X86_64
open X86 Crypto.Baseline
open Crypto.Kzg.FrPow.X86_64 (abiPlatform same_cell_of_read)
open Crypto.X86_64 (Event savedReg byteView)
open Crypto.Kzg.BatchInverse (words)
variable {profile : Profile} {base : Val} {s u v x y out : Cpu}
    {c : Invocation profile base s} {env : Environment c} {tick : Nat} {obs : Trace}

theorem start (c : Invocation profile base s) (env : Environment c) (im : FftImage c) (si : ShiftImage c) :
    ∃ u, Wrap (c := c) env 0 s (initialTrace base s) u ∧ Prepared profile base s u (!backward s) ∧
      SameData (args s) (byteView s.mem) (byteView u.mem) := by
  obtain ⟨w,run,h,cp,same,pc,sp,req⟩ := dispatch c env
  have data := (same.inputs c.valid c.inputs c.inputs.data h.shared).data
  unfold initialTrace
  cases dir : backward s
  · rw [dir] at pc
    obtain ⟨u,step,p,d⟩ := forward_prepare c env (0 + (prologue s).length) sp (shift_target si) h cp pc dir req data
    exact ⟨u,.join (.one run) (.one step),p,same.trans d⟩
  · rw [dir] at pc
    obtain ⟨u,step,p,d⟩ := inverse_prepare c env (0 + (prologue s).length) sp im.target h cp pc dir req data
    exact ⟨u,.join (.one run) (.one step),p,same.trans d⟩

theorem next (r : Pass c env tick u (!backward s) obs x) (im : FftImage c) (si : ShiftImage c) :
    ∃ v, Wrap (c := c) env (tick + obs.length) x (secondTrace base s) v ∧ Prepared profile base s v (backward s) ∧
      SameData (args s) (byteView x.mem) (byteView v.mem) := by
  have h := r.result
  have pc := h.pc
  unfold link at pc
  unfold secondTrace
  cases dir : backward s
  · rw [dir] at pc
    obtain ⟨v,step,p,d⟩ := transform_prepare c env (tick + obs.length) h.stack im.target h.stable h.copies pc dir h.changed.canonical
    exact ⟨v,.one step,p,d⟩
  · rw [dir] at pc
    obtain ⟨v,step,p,d⟩ := scale_prepare c env (tick + obs.length) h.stack (shift_target si) h.stable h.copies pc dir h.changed.canonical
    exact ⟨v,.one step,p,d⟩

def endState (base : Val) (s : Cpu) := {s with
  rip := base + 88#64
  ms := none
  regs := s.regs.set .rsp (s.regs.get .rsp - 56#64)}

def ending (base : Val) (s : Cpu) := observations finishCode (endState base s)

def finalTrace (base : Val) (s : Cpu) :=
  if backward s then ending base s else jumpTrace base (s.regs.get .rsp - 56#64) ++ ending base s

structure Exit (profile : Profile) (base : Val) (s out : Cpu) : Prop where
  status : out.regs.get .rax = 0
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : abiPlatform out = abiPlatform s
  unchanged : ∀ p, (scope profile base s).protected p → ¬(scope profile base s).exclusive p → out.mem.read p = s.mem.read p


theorem close (c : Invocation profile base s) (env : Environment c) (tick : Nat) (h : Stable profile base s y)
    (pc : y.rip = base + 88#64) (sp : y.regs.get .rsp = s.regs.get .rsp - 56#64) (zero : y.regs.get .rax = 0) :
    ∃ out, Wrap (c := c) env tick y (ending base s) out ∧ Exit profile base s out ∧
      SameData (args s) (byteView y.mem) (byteView out.mem) := by
  obtain ⟨trace,out,last⟩ := h.finish c env tick pc sp zero
  have step : Step (c := c) env tick y trace out := ⟨last.ran,last.accesses⟩
  have eq : trace = ending base s := last.nativeTrace.trans
    (Crypto.Kzg.FrPow.X86_64.return_public (t := endState base s) 8#64 h.live rfl pc
      (by simp [endState,sp]))
  refine ⟨out,.one (eq ▸ step),⟨last.status,last.link,last.stack,last.live,last.saved,
      step.platform.trans h.platform,?_⟩,?_⟩
  · rintro p (⟨r,l,hit⟩ | ex) outside
    · exact (last.cells p (.inl ⟨r,l,hit⟩)).trans (h.fixed r l p hit)
    · contradiction
  · exact fun p hit => same_cell_of_read (last.cells p (.inr (.inr hit)))

theorem finish (r : Pass c env tick v (backward s) obs y) :
    ∃ out, Wrap (c := c) env (tick + obs.length) y (finalTrace base s) out ∧ Exit profile base s out ∧
      SameData (args s) (byteView y.mem) (byteView out.mem) := by
  have h := r.result.stable
  have pc := r.result.pc
  have sp := r.result.stack
  unfold link at pc
  unfold finalTrace
  cases dir : backward s
  · rw [dir] at pc
    have site : y.rip = base + 63#64 := pc
    have target : canonical (base + 88#64) = true := (c.parentExecute.code 88 (by cases profile <;> decide +kernel)).1
    have serial := jump_path c site h.live sp target h.fixed
    rw [sp] at serial
    obtain ⟨m,run,cells⟩ := move c env (tick + obs.length) serial
    let t := {jumpEntry base y with mem := m}
    have ha : Stable profile base s t := by
      refine ⟨h.live,run.platform.trans h.platform,?_,?_⟩
      · exact fun p hit => (cells p (.inr (.inl (c.outer_saves_inside p hit)))).trans (h.saved p hit)
      · exact fun r l p hit => (cells p (.inl ⟨_,l,hit⟩)).trans (h.fixed _ l p hit)
    have same : SameData (args s) (byteView y.mem) (byteView t.mem) :=
      fun p hit => same_cell_of_read (cells p (.inr (.inr hit)))
    obtain ⟨out,last,exit,d⟩ := close c env (tick + obs.length + (jumpTrace base (s.regs.get .rsp - 56#64)).length)
      ha rfl sp r.result.zero
    exact ⟨out,.join (.one run) last,exit,same.trans d⟩
  · rw [dir] at pc
    exact close c env (tick + obs.length) h pc sp r.result.zero

structure Result (profile : Profile) (base : Val) (s out : Cpu) : Prop extends Exit profile base s out where
  value : words (poly s) (byteView out.mem) 0 (args s).n = answer (args s) (byteView s.mem)

def stepBound (s : Cpu) := 16 + 5 + 9 + bound s (!backward s) + bound s (backward s)

private theorem observation_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, Crypto.HMACSHA256.X86_64.rangeEvents, List.length_cons, ih]

theorem cost (base : Val) (s : Cpu) (a b : Trace) (l : a.length ≤ bound s (!backward s))
    (r : b.length ≤ bound s (backward s)) :
    (initialTrace base s ++ a ++ secondTrace base s ++ b ++ finalTrace base s).length ≤ stepBound s := by
  have i : (initialTrace base s).length ≤ 16 := by
    unfold initialTrace
    cases backward s
    · change 16 ≤ 16;decide
    · change 15 ≤ 16;decide
  have j : (secondTrace base s).length ≤ 5 := by
    unfold secondTrace
    cases backward s
    · change 5 ≤ 5;decide
    · change 4 ≤ 5;decide
  have k : (finalTrace base s).length ≤ 9 := by
    unfold finalTrace ending
    cases backward s <;> simp only [Bool.false_eq_true,if_false,if_true,List.length_append,observation_length]
    · change 1 + 8 ≤ 9;decide
    · change 8 ≤ 9;decide
  simp only [List.length_append,stepBound]
  omega

end Crypto.Kzg.CosetFft.X86_64

import Proofs.KzgCosetFft.RISCVPass
import Proofs.KzgCosetFft.RISCVFinish
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot epilogueEvents)
open Crypto.Kzg.BatchInverse (words)
variable {base : Addr} {s u v x y out : CPU} {env : Environment base s}
    {tick : Nat} {m n : Machine} {obs : Trace}

theorem start (c : Invocation base s) (env : Environment base s) :
    ∃ n u, Wrap env 0 env.machine s (initialTrace base s) n u ∧ Prepared base s u (!backward s) ∧
      SameData (args s) s.mem u.mem := by
  obtain ⟨l,w,run,h,cp,same,pc,req⟩ := dispatch c env
  have data := (same.inputs c.valid c.inputs c.inputs.data h.shared).data
  have board := env.board.of_system run.system
  unfold initialTrace
  cases dir : backward s
  · rw [dir] at pc
    obtain ⟨n,u,step,p,d⟩ := forward_prepare c env (0 + (prologue s).length) board run.state h cp pc dir req data
    exact ⟨n,u,.join (.one run) (.one step),p,same.trans d⟩
  · rw [dir] at pc
    obtain ⟨n,u,step,p,d⟩ := inverse_prepare c env (0 + (prologue s).length) board run.state h cp pc dir req data
    exact ⟨n,u,.join (.one run) (.one step),p,same.trans d⟩

theorem next (c : Invocation base s) (r : Pass env tick m u (!backward s) obs n x) (board : ScalarBoard n) :
    ∃ l v, Wrap env (tick + obs.length) n x (secondTrace base s) l v ∧ Prepared base s v (backward s) ∧
      SameData (args s) x.mem v.mem := by
  have h := r.result
  have pc := h.pc
  unfold link at pc
  unfold secondTrace
  cases dir : backward s
  · rw [dir] at pc
    obtain ⟨l,v,step,p,d⟩ := transform_prepare c env (tick + obs.length) board r.state h.stable h.copies pc dir h.changed.canonical
    exact ⟨l,v,.one step,p,d⟩
  · rw [dir] at pc
    obtain ⟨l,v,step,p,d⟩ := scale_prepare c env (tick + obs.length) board r.state h.stable h.copies pc dir h.changed.canonical
    exact ⟨l,v,.one step,p,d⟩

def ending (base : Addr) (s : CPU) := epilogueEvents .key (base + 90#64) (s.reg 2#5 - 112#64)

def finalTrace (base : Addr) (s : CPU) :=
  if backward s then ending base s else jumpTrace base ++ ending base s

structure Exit (base : Addr) (s out : CPU) : Prop where
  status : out.reg 10#5 = 0
  link : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  fixedRegisters : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  unchanged : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p


theorem close (c : Invocation base s) (env : Environment base s) (tick : Nat) (h : Stable base s y)
    (pc : y.pc = base + 90#64) (zero : y.reg 10#5 = 0) (state : StateAgrees n y) (board : ScalarBoard n) :
    ∃ l out, Wrap env tick n y (ending base s) l out ∧ Exit base s out ∧ SameData (args s) y.mem out.mem := by
  obtain ⟨trace,l,out,last⟩ := h.finish c env tick pc zero state board
  have step : Step env tick n y trace l out := ⟨last.ran,last.accesses,last.system,last.alive⟩
  refine ⟨l,out,.one (by unfold ending;rw [← last.tracePublic];exact step),⟨last.status,last.link,last.stack,last.saved,?_,?_⟩,?_⟩
  · intro r hr
    apply (last.fixedRegs r hr).trans
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact h.gp
    · exact h.tp
  · rintro p (hit | ex) outside
    · exact (last.cells p (.inl hit)).trans (h.fixed p hit)
    · contradiction
  · exact fun p hit => last.cells p (.inr (.inr hit))

theorem finish (c : Invocation base s) (r : Pass env tick m v (backward s) obs n y) (board : ScalarBoard n) :
    ∃ l out, Wrap env (tick + obs.length) n y (finalTrace base s) l out ∧ Exit base s out ∧
      SameData (args s) y.mem out.mem := by
  have h := r.result.stable
  have pc := r.result.pc
  unfold link at pc
  unfold finalTrace
  cases dir : backward s
  · rw [dir] at pc
    have site : y.pc = base + 68#64 := pc
    obtain ⟨serial,access⟩ := jump_path c site h.fixed
    obtain ⟨k,t,step,agree,grants⟩ := move c env (tick + obs.length) board r.state h.fixed serial access
    have reg (i : Reg) : (jumpEntry base y).reg i = y.reg i := by unfold jumpEntry;unfold CPU.reg;rfl
    have mem : (jumpEntry base y).mem = y.mem := by unfold jumpEntry;rfl
    obtain ⟨ha,same⟩ := h.through c agree grants (reg _) (reg _) (reg _) mem
    have zero : t.reg 10#5 = 0 := (project agree _).trans ((reg _).trans r.result.zero)
    have loc : t.pc = base + 90#64 := agree.pc.symm
    obtain ⟨l,out,last,exit,d⟩ := close c env (tick + obs.length + (jumpTrace base).length)
      ha loc zero step.state (board.of_system step.system)
    exact ⟨l,out,.join (.one step) last,exit,same.trans d⟩
  · rw [dir] at pc
    exact close c env (tick + obs.length) h pc r.result.zero r.state board

structure Result (base : Addr) (s out : CPU) : Prop extends Exit base s out where
  value : words (poly s) out.mem 0 (args s).n = answer (args s) s.mem

def stepBound (s : CPU) := 44 + bound s (!backward s) + bound s (backward s)

theorem cost (base : Addr) (s : CPU) (a b : Trace) (l : a.length ≤ bound s (!backward s))
    (r : b.length ≤ bound s (backward s)) :
    (initialTrace base s ++ a ++ secondTrace base s ++ b ++ finalTrace base s).length ≤ stepBound s := by
  have i : (initialTrace base s).length ≤ 23 := by
    unfold initialTrace prologue
    rw [first_trace]
    cases backward s
    · change 23 ≤ 23;decide
    · change 21 ≤ 23;decide
  have j : (secondTrace base s).length ≤ 5 := by
    unfold secondTrace
    cases backward s <;> change 5 ≤ 5 <;> decide
  have k : (finalTrace base s).length ≤ 16 := by
    unfold finalTrace
    cases backward s
    · change 16 ≤ 16;decide
    · change 15 ≤ 16;decide
  simp only [List.length_append,stepBound]
  omega

end Crypto.Kzg.CosetFft.RISCV64

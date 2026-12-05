import Proofs.KzgRootsOfUnity.X86Iteration

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.Kzg.FrInverse.X86_64 (afterPowerFrame)

structure LoopEnd {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) (out : Cpu) : Prop where
  path : ∃ events : List Event, events.length ≤ initialBound + 1000 * (order - 1) + 2 ∧ LinkedReplay base c.authority s events out
  pc : out.rip = base + 0xc9#64
  stack : out.regs.get .rsp = locals s
  live : out.ms = none
  saved : ∀ p, (savedArea s).Contains p → out.mem.read p = (afterPowerFrame s).mem.read p
  written : Prefix (byteView out.mem) (s.regs.get .rdi) order order

theorem leave_loop_segment {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (current : LoopStart c t order) (fits : order ≤ 2 ^ 32) :
    LoopEnd c (afterGuard t) ∧ LinkedReplay base c.authority t (publicEvents testIndex t) (afterGuard t) := by
  obtain ⟨_, needed, walk⟩ := current.path
  have canonicalTarget := ((c.code .roots).code 0xc9 (by decide +kernel)).1
  have place : t.rip + 35#64 = base + 0xc9#64 := by rw [current.pc, BitVec.add_assoc]; rfl
  have effect := guard_effect t current.live (place.symm ▸ canonicalTarget)
  have live : (afterGuard t).ms = none := effect.2.2.2
  have data : DataGrants c.authority testIndex t := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have last := fragment_replay fragment_starts.2.2.2.1 current.pc
    (walk.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) data live
  have pc := guard_pc current.pc current.live current.index current.orderReg (by omega) fits canonicalTarget
  have mem : (afterGuard t).mem = t.mem := effect.2.2.1
  have regs : (afterGuard t).regs = t.regs := effect.2.1
  exact ⟨⟨⟨_, by simpa only [List.length_append, public_length, show testIndex.length = 2 from rfl]
    using Nat.add_le_add_right needed 2, walk.append last⟩, by simpa using pc, by rw [regs, current.stack], live,
    fun p hit => by rw [mem]; exact current.saves p hit,
    by rw [mem]; exact current.written⟩, last⟩

theorem run_loop {base : Val} {s t : Cpu} {order i : Nat} (c : Invocation base s order)
    (current : LoopStart c t i) (positive : 0 < i) (within : i ≤ order) (fits : order ≤ 2 ^ 32) :
    ∃ out, LoopEnd c out := by
  have walk (remaining : Nat) : ∀ {u : Cpu} {j : Nat}, order - j = remaining →
      LoopStart c u j → 0 < j → j ≤ order → ∃ out, LoopEnd c out := by
    induction remaining with
    | zero =>
      intro u j left data _ bound
      have done : j = order := by omega
      subst j
      exact ⟨_, (leave_loop_segment c data fits).1⟩
    | succ n ih =>
      intro u j remaining data active bound
      obtain ⟨v, next⟩ := iterate c data active (by omega) fits
      exact ih (by omega : order - (j + 1) = n) next (by omega) (by omega)
  exact walk _ rfl current positive within

end Crypto.Kzg.RootsOfUnity.X86_64

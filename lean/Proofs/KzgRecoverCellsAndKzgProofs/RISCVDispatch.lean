import Proofs.KzgRecoverCellsAndKzgProofs.RISCVShortTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open BatchResult (required)
open Gate (runChecks trace)

variable {l : Layout} {v : Input} {s t : CPU} {c : Context}

structure Start (c : Context) (l : Layout) (v : Input) (s : CPU) : Prop where
  entry : Entry l v s
  loaded : Loaded c s
  short : v.capacity < required 0 →
    Allowed c .short (guarded s) ∧ Allowed c .shortLeave (beforeLeave .recover s)
  advance : required 0 ≤ v.capacity → Allowed c .advance (guarded s)
  counts : required 0 ≤ v.capacity → Counts c (pending s)
  stop : required 0 ≤ v.capacity → route v ≠ .proceed → Denial c (route v) (runChecks (pending s))

def screened (s : CPU) := runChecks (pending s)

def screenLog (s : CPU) := prelude s ++ trace (pending s)

attribute [local irreducible] pending guarded

theorem Start.reach (h : Start c l v s) (space : required 0 ≤ v.capacity) : Reach c l v s :=
  ⟨h.entry,h.loaded,space,h.advance space,h.counts space,h.stop space⟩

theorem Reach.screen (h : Reach c l v s) :
    Path c s (screenLog s) (screened s) ∧ (screened s).pc = c.base + Gate.offset (route v) := by
  have g := h.stage
  exact ⟨h.path.append (g.grants.path g.entry g.image),(Gate.result g.entry).1⟩

theorem Reach.same (h : Reach c l v s) (g : Reach c l v t) (sp : s.reg 2 = t.reg 2) :
    screenLog s = screenLog t ∧ (screenLog s).length ≤ 33 := by
  obtain ⟨tail,_,cost⟩ := Gate.paired h.stage.entry g.stage.entry
  exact ⟨congrArg₂ List.append (h.entry.prelude g.entry (h.loaded.pc.trans g.loaded.pc.symm) sp) tail,
    by rw [screenLog,List.length_append,(costs s).2];exact Nat.add_le_add_left cost _⟩

def failureLog (v : Input) (s : CPU) := prelude s ++ rejectedLog v (pending s)

theorem Reach.denied (h : Reach c l v s) (bad : route v ≠ .proceed) :
    Path c s (failureLog v s) (Blocks.denied (route v) (screened s)) ∧
    Rejected v (pending s) (Blocks.denied (route v) (screened s)) := by
  obtain ⟨path,done⟩ := h.stage.stop bad
  exact ⟨h.path.append path,done⟩

theorem Reach.deniedSame (h : Reach c l v s) (g : Reach c l v t)
    (sp : s.reg 2 = t.reg 2) (bad : route v ≠ .proceed) :
    failureLog v s = failureLog v t ∧ (failureLog v s).length ≤ 50 := by
  have stk : Entrance.stack s = Entrance.stack t := by simp only [Entrance.stack,sp]
  have frame : (pending s).reg 2 = (pending t).reg 2 := by rw [h.stack,g.stack,stk]
  obtain ⟨tail,cost⟩ := h.stage.paired g.stage frame bad
  exact ⟨congrArg₂ List.append (h.entry.prelude g.entry (h.loaded.pc.trans g.loaded.pc.symm) sp) tail,
    by rw [failureLog,List.length_append,(costs s).2];exact Nat.add_le_add_left cost _⟩

#print axioms Start.reach
#print axioms Reach.screen
#print axioms Reach.same
#print axioms Reach.denied
#print axioms Reach.deniedSame
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks

import Proofs.KzgRecoverCellsAndKzgProofs.X86ShortTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open BatchResult (required)
open Gate (runChecks trace)

variable {l : Layout} {v : Input} {s t : Cpu} {c : Context}

structure Start (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  entry : Entry l v s
  loaded : Loaded c s
  short : v.capacity < required 0 →
    Allowed c .short (guarded s) ∧ Allowed c .shortLeave (beforeLeave .recover s)
  advance : required 0 ≤ v.capacity → Allowed c .advance (guarded s)
  counts : required 0 ≤ v.capacity → Counts c (pending s)
  stop : required 0 ≤ v.capacity → route v ≠ .proceed → Denial c (route v) (runChecks (pending s))
  below : canonical (c.base + 1394#64) = true
  above : canonical (c.base + 1414#64) = true
  target : canonical (c.base + 1339#64) = true

def screened (s : Cpu) := runChecks (pending s)

def screenLog (s : Cpu) := prelude s ++ trace (pending s)

attribute [local irreducible] pending guarded

theorem Start.reach (h : Start c l v s) (space : required 0 ≤ v.capacity) : Reach c l v s :=
  ⟨h.entry,h.loaded,space,h.advance space,h.counts space,h.stop space,h.below,h.above,h.target⟩

theorem Reach.screen (h : Reach c l v s) :
    Path c s (screenLog s) (screened s) ∧ (screened s).rip = c.base + Gate.offset (route v) := by
  have g := h.stage
  exact ⟨h.path.append (g.grants.path g.entry g.image),(Gate.result g.entry).1⟩

theorem Reach.same (h : Reach c l v s) (g : Reach c l v t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    screenLog s = screenLog t ∧ (screenLog s).length ≤ 27 := by
  obtain ⟨tail,_,cost⟩ := Gate.paired h.stage.entry g.stage.entry
  exact ⟨congrArg₂ List.append (h.entry.prelude g.entry (h.loaded.pc.trans g.loaded.pc.symm) sp) tail,
    by rw [screenLog,List.length_append,(costs s).2];exact Nat.add_le_add_left cost _⟩

def failureLog (v : Input) (s : Cpu) := prelude s ++ rejectedLog v (pending s)

theorem Reach.denied (h : Reach c l v s) (bad : route v ≠ .proceed) :
    Path c s (failureLog v s) (Blocks.denied (route v) (screened s)) ∧
    Rejected v (pending s) (Blocks.denied (route v) (screened s)) := by
  obtain ⟨path,done⟩ := h.stage.stop bad
  exact ⟨h.path.append path,done⟩

theorem Reach.deniedSame (h : Reach c l v s) (g : Reach c l v t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (bad : route v ≠ .proceed) :
    failureLog v s = failureLog v t ∧ (failureLog v s).length ≤ 37 := by
  have stk : Entrance.stack s = Entrance.stack t := by simp only [Entrance.stack,sp]
  have frame : (pending s).regs.get .rsp = (pending t).regs.get .rsp := by rw [h.stack,g.stack,stk]
  obtain ⟨tail,cost⟩ := h.stage.paired g.stage frame bad
  exact ⟨congrArg₂ List.append (h.entry.prelude g.entry (h.loaded.pc.trans g.loaded.pc.symm) sp) tail,
    by rw [failureLog,List.length_append,(costs s).2];exact Nat.add_le_add_left cost _⟩

#print axioms Start.reach
#print axioms Reach.screen
#print axioms Reach.same
#print axioms Reach.denied
#print axioms Reach.deniedSame
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

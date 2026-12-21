import Proofs.KzgRecoverCellsAndKzgProofs.ARMShortTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open BatchResult (required)
open Gate (runChecks trace)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance (savedLink)
variable {l : Layout} {v : Input} {s t : State} {c : Context}

structure Start (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  entry : Entry l v s
  loaded : Loaded c s
  short : v.capacity < required 0 →
    Allowed c .short (guarded s) ∧ Allowed c .shortLeave (beforeLeave .recover s)
  advance : required 0 ≤ v.capacity → Allowed c .advance (guarded s)
  counts : required 0 ≤ v.capacity → Counts c (pending s)
  stop : required 0 ≤ v.capacity → route v ≠ .proceed → Denial c (route v) (runChecks (pending s))

def screened (s : State) := runChecks (pending s)

def screenLog (s : State) := prelude s ++ trace (pending s)

attribute [local irreducible] pending guarded

theorem Start.reach (h : Start c l v s) (space : required 0 ≤ v.capacity) : Reach c l v s :=
  ⟨h.entry,h.loaded,space,h.advance space,h.counts space,h.stop space⟩

theorem Reach.screen (h : Reach c l v s) :
    Path c s (screenLog s) (screened s) ∧ (screened s).pc = c.base + Gate.offset (route v) := by
  have g := h.stage
  exact ⟨h.path.append (g.grants.path g.entry g.image),(Gate.result g.entry).1⟩

theorem Reach.same (h : Reach c l v s) (g : Reach c l v t) (sp : s.sp = t.sp) :
    screenLog s = screenLog t ∧ (screenLog s).length ≤ 27 := by
  have stk : Entrance.stack s = Entrance.stack t := by simp only [Entrance.stack,sp]
  have frame : (pending s).sp = (pending t).sp := by rw [h.stack,g.stack,stk]
  obtain ⟨tail,_,cost⟩ := Gate.paired h.stage.entry g.stage.entry frame
  exact ⟨congrArg₂ List.append (h.entry.prelude g.entry (h.loaded.pc.trans g.loaded.pc.symm) sp) tail,
    by rw [screenLog,List.length_append,(costs s).2];exact Nat.add_le_add_left cost _⟩

def failureLog (v : Input) (s : State) := prelude s ++ rejectedLog v (pending s)

theorem Reach.denied (h : Reach c l v s) (bad : route v ≠ .proceed) :
    Path c s (failureLog v s) (Blocks.denied (route v) (screened s)) ∧
    Rejected v (pending s) (Blocks.denied (route v) (screened s)) := by
  obtain ⟨path,done⟩ := h.stage.stop bad
  exact ⟨h.path.append path,done⟩

theorem Reach.deniedSame (h : Reach c l v s) (g : Reach c l v t)
    (sp : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) (bad : route v ≠ .proceed) :
    failureLog v s = failureLog v t ∧ (failureLog v s).length ≤ 35 := by
  have stk : Entrance.stack s = Entrance.stack t := by simp only [Entrance.stack,sp]
  have frame : (pending s).sp = (pending t).sp := by rw [h.stack,g.stack,stk]
  have ret : (pending s).mem.read64 ((pending s).sp + 8#64) =
      (pending t).mem.read64 ((pending t).sp + 8#64) := by
    rw [h.stack,g.stack,(h.entry.checked h.enough).2.2.2,(g.entry.checked g.enough).2.2.2]
    exact (savedLink s).trans (link.trans (savedLink t).symm)
  obtain ⟨tail,cost⟩ := h.stage.paired g.stage frame ret bad
  exact ⟨congrArg₂ List.append (h.entry.prelude g.entry (h.loaded.pc.trans g.loaded.pc.symm) sp) tail,
    by rw [failureLog,List.length_append,(costs s).2];exact Nat.add_le_add_left cost _⟩

#print axioms Start.reach
#print axioms Reach.screen
#print axioms Reach.same
#print axioms Reach.denied
#print axioms Reach.deniedSame
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks

import Proofs.KzgVerifyCellKzgProofBatch.ARMSumTurn

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

attribute [local irreducible] args located launch result

attribute [local irreducible] advance tested next placed

variable {first other : State} {log prior : Log}

structure Done (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u s : State) : Prop where
  pc : s.pc = c.base + 936#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  totals : Totals.Stored l v p y v.commitments.size s.mem
  source : Totals.Source l v p y s.mem
  live : s.status = .Running

theorem Cursor.done (h : Cursor c l v p y u i s) (endAt : i = v.commitments.size) :
    Done c l v p y u (tested s) := by
  subst i
  obtain ⟨keep,mem,pc,_⟩ := h.effect
  rw [if_neg (Nat.lt_irrefl _)] at pc
  refine ⟨pc,Blocks.sameImage h.image mem,h.bank.move keep ?_,?_,?_,keep.2.2.2.2.2.2.2.2.2.trans h.live⟩
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.totals
  · rw [mem];exact h.source

#print axioms Cursor.done
def length (n : Nat) := n * cycleCost + 2

inductive Loop (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u first : State) : Log → State → Prop where
  | finish {i s prior tail} (reach : Reach c l v p y u first i s prior)
      (eq : i = v.commitments.size) (last : Path c s tail (tested s))
      (size : tail.length = 2) :
      Loop c l v p y u first (prior ++ tail) (tested s)

theorem Loop.done (h : Loop c l v p y u first log s) : Done c l v p y u s := by
  cases h with
  | finish reach eq _ _ => exact reach.cursor.done eq

theorem Loop.steps (h : Loop c l v p y u first log s) : log.length = length v.commitments.size := by
  cases h with
  | finish reach eq _ n =>
    rw [List.length_append,reach.length,n,length,← eq]

theorem Loop.keep (h : Loop c l v p y u first log s) : Arrays.Keep first s := by
  cases h with
  | finish reach _ _ _ => exact reach.keep.trans reach.cursor.effect.1

theorem Loop.outside (h : Loop c l v p y u first log s) (q : Address)
    (stackFree : ¬(stack u).full.Contains q) (free : ¬(Totals.area l v).Contains q) :
    s.mem.cells q = first.mem.cells q := by
  cases h with
  | finish reach _ _ _ =>
    rw [reach.cursor.effect.2.1]
    exact reach.outside q stackFree free

private theorem finishPair (_a : Supply c l v p y u first) (_b : Supply c l v p y w other)
    (same : stack u = stack w) (h : Reach c l v p y u first i s prior)
    (g : Reach c l v p y w other i t prior) (eq : i = v.commitments.size) :
    ∃ log f z, Loop c l v p y u first log f ∧ Loop c l v p y w other log z := by
  obtain ⟨tail,l,r,n⟩ := h.cursor.pair g.cursor same
  exact ⟨_,_,_,.finish h eq l n,.finish g eq r n⟩

theorem Supply.complete (a : Supply c l v p y u first) (b : Supply c l v p y w other)
    (same : stack u = stack w) (fuel : Nat) (h : Reach c l v p y u first i s prior)
    (g : Reach c l v p y w other i t prior) (budget : v.commitments.size ≤ i+fuel) :
    ∃ log f z, Loop c l v p y u first log f ∧ Loop c l v p y w other log z := by
  induction fuel generalizing i s t prior with
  | zero =>
    exact finishPair a b same h g (Nat.le_antisymm h.cursor.totals.bound budget)
  | succ n ih =>
    by_cases lt : i < v.commitments.size
    · obtain ⟨head,body,write,tail,left,right⟩ := a.step b same h g lt
      exact ih (.step h left) (.step g right) (by omega)
    · exact finishPair a b same h g (Nat.le_antisymm h.cursor.totals.bound (Nat.le_of_not_lt lt))

theorem Supply.paired (a : Supply c l v p y u first) (b : Supply c l v p y w other)
    (same : stack u = stack w) (h : Cursor c l v p y u 0 first)
    (g : Cursor c l v p y w 0 other) :
    ∃ log f z, Loop c l v p y u first log f ∧ Loop c l v p y w other log z ∧
      log.length = length v.commitments.size ∧
      Done c l v p y u f ∧ Done c l v p y w z := by
  obtain ⟨es,f,z,l,r⟩ := a.complete b same v.commitments.size (.start h) (.start g) (by omega)
  exact ⟨es,f,z,l,r,l.steps,l.done,r.done⟩

#print axioms Loop.done
#print axioms Loop.steps
#print axioms Loop.keep
#print axioms Loop.outside
#print axioms Supply.complete
#print axioms Supply.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum

import Proofs.KzgVerifyCellKzgProofBatch.X86SumStore

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

attribute [local irreducible] args located launch result

def next (c : Context) (s : Cpu) := advance (placed c s)
def cycleCost := 13 + cost + 5 + 2

structure Turn (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : Cpu) (i : Nat) (s : Cpu) (pre body write post : Log) : Prop where
  site : Site c l v p y u i s
  access : Access c l v u s
  head : Path c s pre (launch c s)
  add : Run c s body
  store : CopyPath c s write
  back : Back c l v p y u i (placed c s)
  tail : Path c (placed c s) post (next c s)
  size : pre.length + body.length + write.length + post.length = cycleCost

variable {pre body write post prior : Log} {first other : Cpu}

theorem Turn.cursor (a : Turn c l v p y u i s pre body write post) :
    Cursor c l v p y u (i+1) (next c s) := a.back.next

theorem Turn.keep (a : Turn c l v p y u i s pre body write post) :
    Arrays.Keep s (next c s) :=
  (a.site.saved.trans (a.site.copy_regs).1).trans a.back.effect.2.1

theorem Turn.outside (a : Turn c l v p y u i s pre body write post)
    (q : Address) (stackFree : ¬(stack u).full.Contains q) (free : ¬(Totals.area l v).Contains q) :
    (byteView (next c s).mem).cells q = (byteView s.mem).cells q :=
  (a.back.outside q stackFree).trans (a.site.away q stackFree free)

inductive Reach (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u first : Cpu) : Nat → Cpu → Log → Prop where
  | start (entry : Cursor c l v p y u 0 first) : Reach c l v p y u first 0 first []
  | step {i s prior pre body write post} (before : Reach c l v p y u first i s prior)
      (turn : Turn c l v p y u i s pre body write post) :
      Reach c l v p y u first (i+1) (next c s) (prior ++ pre ++ body ++ write ++ post)

theorem Reach.cursor (h : Reach c l v p y u first i s prior) :
    Cursor c l v p y u i s := by
  cases h with
  | start entry => exact entry
  | step _ a => exact a.cursor

theorem Reach.length (h : Reach c l v p y u first i s prior) :
    prior.length = i * cycleCost := by
  induction h with
  | start => simp
  | step _ a ih =>
    simp only [List.length_append,ih,Nat.succ_mul]
    have eq := a.size
    omega

theorem Reach.keep (h : Reach c l v p y u first i s prior) : Arrays.Keep first s := by
  induction h with
  | start => simp [Arrays.Keep]
  | step _ a ih => exact ih.trans a.keep

theorem Reach.outside (h : Reach c l v p y u first i s prior)
    (q : Address) (stackFree : ¬(stack u).full.Contains q) (free : ¬(Totals.area l v).Contains q) :
    (byteView s.mem).cells q = (byteView first.mem).cells q := by
  induction h with
  | start => rfl
  | step _ a ih => exact (a.outside q stackFree free).trans ih

structure Supply (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u first : Cpu) : Prop where
  entry : ∀ {i s prior}, Reach c l v p y u first i s prior → i < v.commitments.size →
    Visit c l v p y u i s ∧ AccessAt (target c) c.auth (launch c s) ∧ Access c l v u s
  test : ∀ {i s prior}, Reach c l v p y u first i s prior → Test c s

theorem Supply.step (a : Supply c l v p y u first) (b : Supply c l v p y w other)
    (same : stack u = stack w) (h : Reach c l v p y u first i s prior)
    (g : Reach c l v p y w other i t prior) (lt : i < v.commitments.size) :
    ∃ pre body write post, Turn c l v p y u i s pre body write post ∧
      Turn c l v p y w i t pre body write post := by
  obtain ⟨lsite,childA,ra⟩ := a.entry h lt
  obtain ⟨rsite,childB,rb⟩ := b.entry g lt
  have left := lsite.site childA
  have right := rsite.site childB
  obtain ⟨pre,lh,rh,len⟩ := lsite.paired rsite same
  obtain ⟨body,lc,rc⟩ := left.paired right same
  obtain ⟨lw,la⟩ := left.writes ra
  obtain ⟨rw,ba⟩ := right.writes rb
  have eq := left.same_log right same
  obtain ⟨post,lp,rp,n⟩ := la.pair ba same
  have size : pre.length + body.length + (copyLog c s).length + post.length = cycleCost := by
    rw [len,lc.length,n];rfl
  exact ⟨pre,body,copyLog c s,post,⟨left,ra,lh,lc,lw,la,lp,size⟩,
    ⟨right,rb,rh,rc,eq.symm ▸ rw,ba,rp,size⟩⟩

#print axioms Turn.cursor
#print axioms Turn.keep
#print axioms Turn.outside
#print axioms Reach.cursor
#print axioms Reach.length
#print axioms Reach.keep
#print axioms Reach.outside
#print axioms Supply.step
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum

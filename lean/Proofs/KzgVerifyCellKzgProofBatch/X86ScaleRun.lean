import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleLoop

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)

attribute [local irreducible] init loopCost
variable {log : Events}

structure Plan (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u s : Cpu) : Prop where
  start : Start c l v p y es u s
  supply : BatchSupply c l v p y es u (init s)

structure Execution (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u s : Cpu) (log : Events) (t : Cpu) : Prop where
  start : Start c l v p y es u s
  ran : ∃ head body, log = head ++ body ∧ Path c s head (init s) ∧ head.length = 5 ∧
    Loop c l v p y es u (init s) body t

theorem Plan.paired (a : Plan c l v p y es u s) (b : Plan c l v p y es w t)
    (same : stack u = stack w) :
    ∃ log m n, Execution c l v p y es u s log m ∧ Execution c l v p y es w t log n := by
  obtain ⟨head,left,right,len⟩ := a.start.pair b.start same
  obtain ⟨body,m,n,L,R⟩ := a.supply.paired b.supply same a.start.cursor b.start.cursor
  exact ⟨head ++ body,m,n,⟨a.start,head,body,rfl,left,len,L⟩,⟨b.start,head,body,rfl,right,len,R⟩⟩

variable (h : Execution c l v p y es u s log t)
include h

theorem Execution.done : Done c l v p y es u t := by
  obtain ⟨_,_,_,_,_,run⟩ := h.ran
  exact run.done

theorem Execution.keep : Arrays.Keep s t := by
  obtain ⟨_,_,_,_,_,run⟩ := h.ran
  exact (init_effect s h.start.live).1.trans run.keep

theorem Execution.bound : log.length ≤ 5 + loopCost v.commitments.size := by
  obtain ⟨_,_,rfl,_,len,run⟩ := h.ran
  rw [List.length_append,len]
  exact Nat.add_le_add_left run.bound _

theorem Execution.outside (q : Address) (free : ¬(stack u).full.Contains q)
    (exp : ¬(Scaling.exponent l v).Contains q) (temp : ¬(Accumulator.temporary l v).Contains q)
    (away : ¬(Scaling.area l v).Contains q) : (byteView t.mem).cells q = (byteView s.mem).cells q := by
  obtain ⟨_,_,_,_,_,run⟩ := h.ran
  exact (run.outside q free temp away).trans (h.start.outside q free exp)

theorem Execution.column (j : Nat) (lt : j < 8) : Unchanged (byteView s.mem) (byteView t.mem) (Columns.area l v j) := by
  have r := h.done.bank.room
  exact fun q hit => h.outside q (fun bad => r.space.scratch q
    ⟨bad,(Columns.usable r.space.valid r.ready j (by omega)).inside q hit⟩)
    (fun bad => Scaling.exponent_column r j (by omega) q ⟨bad,hit⟩)
    (fun bad => Accumulator.temporary_column r j (by omega) q ⟨bad,hit⟩)
    (fun bad => Columns.separate r.space.valid r.ready lt (by decide) q ⟨hit,bad⟩)

theorem Execution.point (k : Linear) : Unchanged (byteView s.mem) (byteView t.mem) (k.output l v) := by
  have r := h.done.bank.room
  exact fun q hit => h.outside q
    (fun bad => r.space.scratch q ⟨bad,(Linear.output_info k r).inside q hit⟩)
    (fun bad => Scaling.exponent_point r k q ⟨bad,hit⟩)
    (fun bad => Accumulator.temporary_point r k q ⟨bad,hit⟩)
    (fun bad => (k.prior r (i := 8) (by decide)).2 q ⟨bad,hit⟩)

#print axioms Plan.paired
#print axioms Execution.done
#print axioms Execution.keep
#print axioms Execution.bound
#print axioms Execution.outside
#print axioms Execution.column
#print axioms Execution.point
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale

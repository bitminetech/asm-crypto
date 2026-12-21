import Proofs.KzgVerifyCellKzgProofBatch.X86VisitOutside

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Entrance.Rows (tested)
open Crypto.Baseline (Address)


theorem Cells.Step.outside {r result} (h : Cells.Step c l v t p ys s r result u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  cases h with
  | more visit pass _ _ =>
    exact (pass.frame visit.state q free).trans (visit.outside q free away)
  | bad visit fail _ _ =>
    rw [(Entrance.Rows.gate_frame .cells _).2.1]
    exact visit.outside q free away

theorem Cells.reachedOutside {rs} (h : Cells.Reach c l v t p s rs ys u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  induction h with
  | start => rfl
  | append _ run _ ih => exact (Cells.Step.outside run q free away).trans ih

theorem Cells.runOutside {log result} (h : Cells.Run c l v t p s log result u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  cases h with
  | @complete rs ys z _ _ prev _ exit =>
    obtain ⟨_,rfl⟩ := exit
    have here : Cells.Here c l v t p ys z := prev.here
    rw [here.cursor.frame.2.1]
    exact Cells.reachedOutside prev q free away
  | error prev run =>
    exact (Cells.Step.outside run q free away).trans (Cells.reachedOutside prev q free away)

#print axioms Cells.Step.outside
#print axioms Cells.reachedOutside
#print axioms Cells.runOutside

theorem Proofs.Step.outside {r result} (h : Proofs.Step c l v t p ys ps s r result u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  cases h with
  | more visit pass _ _ =>
    exact (pass.frame visit.state q free).trans (visit.outside q free away)
  | bad visit fail _ _ =>
    obtain ⟨_,_,_,mem,_⟩ := fail.effect
    rw [mem]
    exact visit.outside q free away

theorem Proofs.reachedOutside {rs} (h : Proofs.Reach c l v t p ys s rs ps u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  induction h with
  | start => rfl
  | append _ run _ ih => exact (Proofs.Step.outside run q free away).trans ih

theorem Proofs.runOutside {log result} (h : Proofs.Run c l v t p ys s log result u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  cases h with
  | @complete rs ps z _ _ prev _ exit =>
    obtain ⟨_,rfl⟩ := exit
    have here : Proofs.Here c l v t p ys ps z := prev.here
    rw [here.cursor.frame.2.1]
    exact Proofs.reachedOutside prev q free away
  | error prev run =>
    exact (Proofs.Step.outside run q free away).trans (Proofs.reachedOutside prev q free away)

#print axioms Proofs.Step.outside
#print axioms Proofs.reachedOutside
#print axioms Proofs.runOutside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64

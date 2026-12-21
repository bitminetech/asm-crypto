import Proofs.KzgVerifyCellKzgProofBatch.TableOutside
import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationOutside

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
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


theorem Step.outside {r result} (run : Step c l v t p s r result u)
    (first : Active c l v t p s)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  cases run with
  | more visit post _ _ next =>
    obtain ⟨bytes,_,ok⟩ := Table.Prefix.Checked.lastKey next.here.checked visit.invoke.lt
    have choice := visit.select post.branch bytes ok
    have go := (choice.advance first.rights).run
    have room := go.table.room
    rw [go.resume.effect.2.2.1,go.toPositioned.snapshot.changes_eq,go.stack]
    refine (room.localWrite _ 104#64 _ (by decide) q free).trans ?_
    exact (room.updateOutside _ visit.invoke.lt _ q free away).trans (visit.outside q free away)
  | bad visit _ _ fail _ =>
    obtain ⟨_,_,_,mem,_⟩ := fail.effect
    rw [mem]
    exact visit.outside q free away

theorem Reach.outside {rs} (h : Reach c l v t s rs p u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  induction h with
  | init => rfl
  | append prev step ih => exact (step.outside prev.active q free away).trans ih

theorem Loop.outside {j result} (h : Loop c l v t s j result u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  cases h with
  | complete prev _ _ =>
    rw [prev.active.here.cursor.frame.2.1]
    exact prev.outside q free away
  | error prev run =>
    exact (run.outside prev.active q free away).trans (prev.outside q free away)

#print axioms Step.outside
#print axioms Reach.outside
#print axioms Loop.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments

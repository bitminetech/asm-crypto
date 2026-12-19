import Proofs.KzgTrustedSetupOfBytes.ARMEntry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

open Wrapper (moveLog)
attribute [local irreducible] start prepared

open Crypto.BlsExpandMessageXmd.ARM64 (observations)

theorem Entry.at_moves (p : Entry l base a) : (start a).pc = base + 28#64 := by
  rw [p.capture.pc,p.regs.pc]

theorem Entry.moves (p : Entry l base a) :
    LinkedExecution (imageAt base) (start a) (moveLog (start a)) (prepared a) := by
  unfold prepared
  exact Wrapper.moves_linked _ p.at_moves (p.capture.live.trans p.regs.live)
    (p.image _ (p.effect.effect l.out))

theorem Entry.begin_pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp) :
    ∃ e : List InstructionObservation, e.length = 11 ∧ LinkedExecution (imageAt base) a e (prepared a) ∧
      LinkedExecution (imageAt base) b e (prepared b) := by
  have eq : moveLog (start a) = moveLog (start b) := by
    rw [moveLog,moveLog,p.at_moves,q.at_moves,p.capture.stack,q.capture.stack,sp]
  have left : LinkedExecution (imageAt base) a (Wrapper.captureEvents base (a.sp)) (start a) := by
    unfold start
    exact Wrapper.capture_linked a p.regs.pc p.regs.live
      (p.image a ⟨.refl _,fun _ _ _ => rfl⟩) p.aligned p.frame p.save
  have right : LinkedExecution (imageAt base) b (Wrapper.captureEvents base (b.sp)) (start b) := by
    unfold start
    exact Wrapper.capture_linked b q.regs.pc q.regs.live
      (q.image b ⟨.refl _,fun _ _ _ => rfl⟩) q.aligned q.frame q.save
  rw [← sp] at right
  exact ⟨Wrapper.captureEvents base (a.sp) ++ moveLog (start a),rfl,left.append p.moves,
    right.append (by rw [eq]; exact q.moves)⟩

#print axioms Entry.at_moves
#print axioms Entry.moves
#print axioms Entry.begin_pair

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

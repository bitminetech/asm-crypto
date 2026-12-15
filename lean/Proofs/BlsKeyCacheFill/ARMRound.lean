import Proofs.BlsKeyCacheFill.Preservation
import Proofs.BlsKeyCacheFill.ARMCycle
import Proofs.BlsKeyCacheFill.ARMExit

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

variable {origin : State} {base : Word}

structure Ready (base : Word) (origin : State) (i : Nat) (s : State) : Prop extends Cycle base origin i s where
  saved : Saved origin s
  frame : Preserves (request origin) (layoutAt origin) origin.mem s.mem

theorem Started.ready (h : Started origin s) (room : (layoutAt origin).Good) (v : (request origin).Valid)
    (apart : Apart (request origin) (layoutAt origin).area) :
    Ready origin.pc origin (request origin).first s := by
  refine ⟨h.cycle room v apart,?_,?_⟩
  · unfold Saved
    rw [h.memory]
    exact fun _ _ => rfl
  · rw [h.memory]
    exact (saved_outside origin room).preserves _

theorem Returning.ready (h : Returning base origin i s)
    (room : Space (request origin) i (layoutAt origin))
    (saved : Saved origin s)
    (frame : Preserves (request origin) (layoutAt origin) origin.mem s.mem) :
    Ready base origin (i+1) (next s) := by
  obtain ⟨_,m,_⟩ := next_effect h.regs
  refine ⟨h.advance room,?_,?_⟩
  · unfold Saved
    rw [m]
    exact saved
  · rw [m]
    exact frame

theorem Ready.hit_next (h : Ready base origin i s)
    (room : Space (request origin) i (layoutAt origin))
    (q : Scanned base (request origin) i s t)
    (yes : ((request origin).entryAt s.mem i).hit ((request origin).keyAt s.mem i)) :
    Ready base origin (i+1) (next t) := by
  apply (h.toCycle.hit room q yes).ready room
  · unfold Saved
    rw [q.memory]
    exact h.saved
  · rw [q.memory]
    exact h.frame

theorem Ready.miss_next (h : Ready base origin i s)
    (room : Space (request origin) i (layoutAt origin)) (access : Access (request origin) i (layoutAt origin) u.mem)
    (q : Scanned base (request origin) i s t)
    (no : ¬((request origin).entryAt s.mem i).hit ((request origin).keyAt s.mem i))
    (k : Validated base (request origin) i (layoutAt origin) t u)
    (safe : Intact (layoutAt origin) t.mem u.mem)
    (outside : Outside (layoutAt origin).area t.mem u.mem) :
    Ready base origin (i+1) (next (commit u)) := by
  obtain ⟨_,w,_⟩ := commit_effect room k.slot k.stack access
  have localWrite := write_last_outside (m := u.mem) room.valid room.active (layoutAt origin).low (u.readReg64 .x0)
  rw [q.memory] at safe outside
  apply (h.toCycle.miss room q no k access).ready room
  · unfold Saved
    rw [w]
    exact Intact.trans (Intact.trans h.saved safe) (room.protect localWrite)
  · rw [w]
    exact (h.frame.trans (outside.preserves _)).trans (room.preserves localWrite)

end Crypto.BlsKeyCacheFill.ARM64

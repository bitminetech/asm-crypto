import Proofs.BlsKeyCacheFill.Preservation
import Proofs.BlsKeyCacheFill.RISCVCycle
import Proofs.BlsKeyCacheFill.RISCVExit

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

variable {origin : CPU} {base : Word}

structure Ready (base : Word) (origin : CPU) (i : Nat) (s : CPU) : Prop extends Cycle base origin i s where
  saved : Saved origin s

theorem Started.ready (h : Started origin s) (room : (layoutAt origin).Good) (v : (request origin).Valid)
    (apart : Apart (request origin) (layoutAt origin).area) :
    Ready origin.pc origin (request origin).first s := by
  refine ⟨h.cycle room v apart,?_⟩
  · unfold Saved
    rw [h.memory]
    exact fun _ _ => rfl

theorem Returning.ready (h : Returning base origin i s)
    (room : Space (request origin) i (layoutAt origin))
    (saved : Saved origin s) :
    Ready base origin (i+1) (next s) := by
  obtain ⟨_,m,_⟩ := next_effect h.regs
  refine ⟨h.advance room,?_⟩
  · unfold Saved
    rw [m]
    exact saved

theorem Ready.hit_next (h : Ready base origin i s)
    (room : Space (request origin) i (layoutAt origin))
    (q : Scanned base (request origin) i s t)
    (yes : ((request origin).entryAt s.mem i).hit ((request origin).keyAt s.mem i)) :
    Ready base origin (i+1) (next t) := by
  apply (h.toCycle.hit room q yes).ready room
  · unfold Saved
    rw [q.memory]
    exact h.saved

theorem Ready.miss_next (h : Ready base origin i s)
    (room : Space (request origin) i (layoutAt origin))
    (q : Scanned base (request origin) i s t)
    (no : ¬((request origin).entryAt s.mem i).hit ((request origin).keyAt s.mem i))
    (k : Validated base (request origin) i (layoutAt origin) t u)
    (safe : Intact (layoutAt origin) t.mem u.mem) :
    Ready base origin (i+1) (next (commit u)) := by
  obtain ⟨_,w,_⟩ := commit_effect room k.slot k.stack
  have localWrite := write_first_outside (m := u.mem) room.valid room.active (layoutAt origin).low (u.reg 10#5)
  rw [q.memory] at safe
  apply (h.toCycle.miss room q no k).ready room
  · unfold Saved
    rw [w]
    exact Intact.trans (Intact.trans h.saved safe) (room.protect localWrite)

end Crypto.BlsKeyCacheFill.RISCV64

import Proofs.BlsKeyCacheFill.Preservation
import Proofs.BlsKeyCacheFill.X86Cycle
import Proofs.BlsKeyCacheFill.X86Exit

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

variable {origin : Cpu} {base : Word}

structure Ready (base : Word) (origin : Cpu) (i : Nat) (s : Cpu) : Prop extends Cycle base origin i s where
  saved : Saved origin s
  frame : Preserves (request origin) (layoutAt origin) (byteView origin.mem) (byteView s.mem)

theorem Started.ready (h : Started origin s) (room : (layoutAt origin).Good) (v : (request origin).Valid)
    (apart : Apart (request origin) (layoutAt origin).area) :
    Ready origin.rip origin (request origin).first s := by
  refine ⟨h.cycle room v apart,?_,?_⟩
  · unfold Saved
    rw [h.memory]
    exact fun _ _ => rfl
  · rw [h.memory]
    exact (saved_outside origin room).preserves _

theorem Returning.ready (h : Returning base origin i s)
    (room : Space (request origin) i (layoutAt origin)) (live : origin.ms = none) (site : canonical (base+47#64) = true)
    (saved : Saved origin s)
    (frame : Preserves (request origin) (layoutAt origin) (byteView origin.mem) (byteView s.mem)) :
    Ready base origin (i+1) (next s) := by
  obtain ⟨_,m,_⟩ := next_effect h.regs (h.live.trans live)
    (by rw [h.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc];exact site)
  refine ⟨h.advance room live site,?_,?_⟩
  · unfold Saved
    rw [m]
    exact saved
  · rw [m]
    exact frame

theorem Ready.hit_next (h : Ready base origin i s)
    (room : Space (request origin) i (layoutAt origin)) (live : origin.ms = none) (site : canonical (base+47#64) = true)
    (q : Scanned base (request origin) i s t)
    (yes : ((request origin).entryAt (byteView s.mem) i).hit ((request origin).keyAt (byteView s.mem) i)) :
    Ready base origin (i+1) (next t) := by
  apply (h.toCycle.hit room q yes).ready room live site
  · unfold Saved
    rw [q.memory]
    exact h.saved
  · rw [q.memory]
    exact h.frame

theorem Ready.miss_next (h : Ready base origin i s)
    (room : Space (request origin) i (layoutAt origin)) (live : origin.ms = none) (site : canonical (base+47#64) = true) (bad : canonical (base+465#64) = true)
    (done : canonical (base+472#64) = true)
    (q : Scanned base (request origin) i s t)
    (no : ¬((request origin).entryAt (byteView s.mem) i).hit ((request origin).keyAt (byteView s.mem) i))
    (k : Validated base (request origin) i (layoutAt origin) t u)
    (safe : Intact (layoutAt origin) (byteView t.mem) (byteView u.mem))
    (outside : Outside (layoutAt origin).area (byteView t.mem) (byteView u.mem)) :
    Ready base origin (i+1) (next (commit u)) := by
  obtain ⟨_,w,_⟩ := commit_effect room k.slot k.stack (k.live.trans (q.live.trans (h.live.trans live)))
    (by rw [k.pc,BitVec.add_assoc];exact bad) (by rw [k.pc,BitVec.add_assoc];exact done)
  have localWrite := write_first_outside (m := (byteView u.mem)) room.valid room.active (layoutAt origin).low (u.regs.get .rax)
  rw [q.memory] at safe outside
  apply (h.toCycle.miss room q no k live bad done).ready room live site
  · unfold Saved
    rw [w]
    exact Intact.trans (Intact.trans h.saved safe) (room.protect localWrite)
  · rw [w]
    exact (h.frame.trans (outside.preserves _)).trans (room.preserves localWrite)

end Crypto.BlsKeyCacheFill.X86_64

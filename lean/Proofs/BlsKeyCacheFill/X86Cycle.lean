import Proofs.BlsKeyCacheFill.X86Start

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

variable {origin : Cpu} {base : Word}

structure Cycle (base : Word) (origin : Cpu) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = base+47#64
  stack : s.regs.get .rsp = (layoutAt origin).low
  regs : Registers (request origin) i s
  cursor : Cursor (request origin) (byteView origin.mem) (byteView s.mem) i
  small : i < 2^64
  live : s.ms = origin.ms

theorem Started.cycle (h : Started origin s) (room : (layoutAt origin).Good) (v : (request origin).Valid)
    (apart : Apart (request origin) (layoutAt origin).area) :
    Cycle origin.rip origin (request origin).first s :=
  ⟨h.pc,h.stack,h.regs,h.cursor room v apart,BitVec.isLt _,h.live⟩

structure Returning (base : Word) (origin : Cpu) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = base+472#64
  stack : s.regs.get .rsp = (layoutAt origin).low
  regs : Registers (request origin) i s
  cursor : Cursor (request origin) (byteView origin.mem) (byteView s.mem) (i+1)
  live : s.ms = origin.ms

theorem Returning.advance (h : Returning base origin i s)
    (room : Space (request origin) i (layoutAt origin))
    (live : origin.ms = none) (site : canonical (base+47#64) = true) :
    Cycle base origin (i+1) (next s) := by
  obtain ⟨k,m,p,sp,run⟩ := next_effect h.regs (h.live.trans live)
    (by rw [h.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc];exact site)
  refine ⟨?_,sp.trans h.stack,k,?_,lt_of_le_of_lt room.active.2 room.valid.stop_small,run.trans h.live⟩
  · rw [p,h.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · rw [m];exact h.cursor

theorem Cycle.hit (h : Cycle base origin i s) (room : Space (request origin) i (layoutAt origin))
    (q : Scanned base (request origin) i s t)
    (yes : ((request origin).entryAt (byteView s.mem) i).hit ((request origin).keyAt (byteView s.mem) i)) :
    Returning base origin i t := by
  refine ⟨?_,q.stack.trans h.stack,q.slot.toRegisters,?_,q.live.trans h.live⟩
  · rw [q.pc,if_pos yes]
  · rw [q.memory]
    exact h.cursor.advance room.valid room.apart room.active (cached yes)

theorem Cycle.miss (h : Cycle base origin i s) (room : Space (request origin) i (layoutAt origin))
    (q : Scanned base (request origin) i s t)
    (no : ¬((request origin).entryAt (byteView s.mem) i).hit ((request origin).keyAt (byteView s.mem) i))
    (k : Validated base (request origin) i (layoutAt origin) t u)
    (live : origin.ms = none) (bad : canonical (base+465#64) = true)
    (done : canonical (base+472#64) = true) :
    Returning base origin i (commit u) := by
  have cursor : Cursor (request origin) (byteView origin.mem) (byteView t.mem) i := by rw [q.memory];exact h.cursor
  have old : ¬((request origin).entryAt (byteView t.mem) i).hit ((request origin).keyAt (byteView t.mem) i) := by
    rw [q.memory];exact no
  have miss := mt (k.frame.same_hit room.valid room.active).mp old
  have run := k.live.trans (q.live.trans h.live)
  obtain ⟨z,w,p⟩ := commit_updated room k.slot k.stack (run.trans live)
    (by rw [k.pc,BitVec.add_assoc];exact bad) (by rw [k.pc,BitVec.add_assoc];exact done)
    (k.status_now room) miss k.point
  refine ⟨?_,z.stack.trans k.stack,(k.slot.keep z).toRegisters,?_,z.live.trans run⟩
  · rw [p,k.pc,BitVec.add_assoc]
    rfl
  · exact (cursor.held room.valid k.frame).advance room.valid room.apart room.active w

end Crypto.BlsKeyCacheFill.X86_64

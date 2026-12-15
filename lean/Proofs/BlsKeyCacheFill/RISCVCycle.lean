import Proofs.BlsKeyCacheFill.RISCVStart

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

variable {origin : CPU} {base : Word}

structure Cycle (base : Word) (origin : CPU) (i : Nat) (s : CPU) : Prop where
  pc : s.pc = base+56#64
  stack : s.reg 2#5 = (layoutAt origin).low
  regs : Registers (request origin) i s
  cursor : Cursor (request origin) origin.mem s.mem i
  small : i < 2^64

theorem Started.cycle (h : Started origin s) (room : (layoutAt origin).Good) (v : (request origin).Valid)
    (apart : Apart (request origin) (layoutAt origin).area) :
    Cycle origin.pc origin (request origin).first s :=
  ⟨h.pc,h.stack,h.regs,h.cursor room v apart,BitVec.isLt _⟩

structure Returning (base : Word) (origin : CPU) (i : Nat) (s : CPU) : Prop where
  pc : s.pc = base+214#64
  stack : s.reg 2#5 = (layoutAt origin).low
  regs : Registers (request origin) i s
  cursor : Cursor (request origin) origin.mem s.mem (i+1)

theorem Returning.advance (h : Returning base origin i s)
    (room : Space (request origin) i (layoutAt origin)) :
    Cycle base origin (i+1) (next s) := by
  obtain ⟨k,m,p,sp⟩ := next_effect h.regs
  refine ⟨?_,sp.trans h.stack,k,?_,lt_of_le_of_lt room.active.2 room.valid.stop_small⟩
  · rw [p,h.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · rw [m];exact h.cursor

theorem Cycle.hit (h : Cycle base origin i s) (room : Space (request origin) i (layoutAt origin))
    (q : Scanned base (request origin) i s t)
    (yes : ((request origin).entryAt s.mem i).hit ((request origin).keyAt s.mem i)) :
    Returning base origin i t := by
  refine ⟨?_,q.stack.trans h.stack,q.slot.toRegisters,?_⟩
  · rw [q.pc,if_pos yes]
  · rw [q.memory]
    exact h.cursor.advance room.valid room.apart room.active (cached yes)

theorem Cycle.miss (h : Cycle base origin i s) (room : Space (request origin) i (layoutAt origin))
    (q : Scanned base (request origin) i s t)
    (no : ¬((request origin).entryAt s.mem i).hit ((request origin).keyAt s.mem i))
    (k : Validated base (request origin) i (layoutAt origin) t u) :
    Returning base origin i (commit u) := by
  have cursor : Cursor (request origin) origin.mem t.mem i := by rw [q.memory];exact h.cursor
  have old : ¬((request origin).entryAt t.mem i).hit ((request origin).keyAt t.mem i) := by
    rw [q.memory];exact no
  have miss := mt (k.frame.same_hit room.valid room.active).mp old
  obtain ⟨z,w,p⟩ := commit_updated room k.slot k.stack
    (k.status_now room) miss k.point
  refine ⟨?_,z.stack.trans k.stack,(k.slot.keep z).toRegisters,?_⟩
  · rw [p,k.pc,BitVec.add_assoc]
    rfl
  · exact (cursor.held room.valid k.frame).advance room.valid room.apart room.active w

end Crypto.BlsKeyCacheFill.RISCV64

import Proofs.BlsKeyCacheFill.RISCVBounds

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

structure Bounded (s t : CPU) : Prop where
  pc : t.pc = s.pc + 56#64
  stack : t.reg 2#5 = s.reg 2#5 - 256#64
  keys : t.reg 9#5 = s.reg 10#5
  first : t.reg 18#5 = (saved s).mem.read64 (s.reg 11#5)
  cache : t.reg 19#5 = s.reg 13#5
  bound : t.reg 20#5 = clipped ((saved s).mem.read64 (s.reg 11#5))
    ((saved s).mem.read64 (s.reg 12#5)) ((saved s).mem.read64 (s.reg 13#5 + 24#64))
  memory : t.mem = (saved s).mem

theorem initialized_bounds {s t : CPU} (h : Initialized s t) : Bounded s (bounded t) := by
  rw [bounds_effect]
  have eq1 : t.reg 18#5 = (saved s).mem.read64 (s.reg 11#5) := h.first
  have eq2 : t.reg 5#5 = (saved s).mem.read64 (s.reg 13#5 + 24#64) := h.capacity
  have eq3 : t.reg 20#5 = (saved s).mem.read64 (s.reg 11#5) + (saved s).mem.read64 (s.reg 12#5) := h.bound
  simp only [eq1,eq2,eq3]
  split
  · rename_i wrapped
    constructor <;> simp (config := {decide := true}) [Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,
      h.pc,h.memory,BitVec.add_assoc,clipped,wrapped] <;> first | exact h.stack | exact h.input | exact h.first | exact h.dest
  · rename_i noCarry
    split
    · rename_i le
      exact ⟨by simp [CPU.advance,h.pc,BitVec.add_assoc],h.stack,h.input,h.first,h.dest,by rw [clipped,if_neg noCarry,if_pos le];exact h.bound,h.memory⟩
    · rename_i gt
      constructor <;> simp (config := {decide := true}) [Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,
        h.pc,h.memory,BitVec.add_assoc,clipped,noCarry,gt] <;> first | exact h.stack | exact h.input | exact h.first | exact h.dest

end Crypto.BlsKeyCacheFill.RISCV64

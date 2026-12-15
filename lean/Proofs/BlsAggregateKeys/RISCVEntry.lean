import Proofs.BlsAggregateKeys.RISCVCapture
import Proofs.BlsAggregateKeys.RISCVRestore

set_option maxRecDepth 19000
set_option maxHeartbeats 3800000

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)


def header (s : CPU) := Header.read (s.mem) (listBase s)
def afterCapture (s : CPU) := execute capture s

structure Captured (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 496#64
  source : t.reg 9#5 = listBase s
  output : t.reg 18#5 = (output s).base
  offset : t.reg 19#5 = BitVec.ofNat 64 (header s).offset
  count : t.reg 20#5 = (header s).remaining 0
  memory : t.mem = (saved s).mem
  pc : t.pc = s.pc + if (header s).count = 0 then 238#64 else 44#64

private theorem captured_aux (s u : CPU) (h : Initialized s u)
    (intact : Header.read (saved s).mem (listBase s) = header s) :
    Captured s (execute emptyGate u) := by
  have g := empty_branch u
  have off : u.reg 19 = (saved s).mem.read64 (listBase s + 8#64) := h.offset
  have count : u.reg 20 = (saved s).mem.read64 (listBase s + 16#64) := h.count
  have r (i) : (execute emptyGate u).reg i = u.reg i := by simp only [CPU.reg,g.regs]
  refine ⟨?_,?_,?_,?_,?_,g.mem.trans h.memory,?_⟩
  · rw [r];exact h.stack
  · rw [r];exact h.input
  · rw [r];exact h.output
  · rw [r];exact off.trans ((Header.offset_eq _ _).trans (by rw [intact]))
  · rw [r,Header.remaining_zero];exact count.trans ((Header.remaining_eq _ _).trans (by rw [intact]))
  · rw [g.pc,h.pc,count]
    simp only [Header.is_empty,intact]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem capture_effect (s : CPU)
    (intact : Header.read (saved s).mem (listBase s) = header s) :
    Captured s (afterCapture s) := by
  have eq : afterCapture s = execute emptyGate (execute (saveCode ++ pointers) s) := by
    rw [afterCapture,capture_bytes]
    simp only [execute,List.foldl_append]
  rw [eq]
  exact captured_aux s _ (initial_effect s) intact

end Crypto.BlsAggregateKeys.RISCV64

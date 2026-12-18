import Proofs.BlsAggregate.RISCVPrepare
import Proofs.BlsAggregate.RISCVIterate
import Proofs.BlsAggregate.RISCVExchange
import Proofs.BlsAggregate.Cursor

set_option maxRecDepth 19000
set_option maxHeartbeats 2400000
namespace Crypto.BlsAggregate.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open EthLib.Cryptography.Bls (BLSSignature)

def rotate (s : CPU) := execute iterate (execute exchange s)

structure Rotated (o : CPU) (i : Nat) (side : Bool) (tail : Signatures) (s t : CPU) : Prop where
  regs : Registers o (i+1) (!side) t
  memory : t.mem = s.mem
  pc : t.pc = o.pc + if tail = [] then 222#64 else 186#64

theorem rotate_effect {o s : CPU} {i : Nat} {side : Bool}
    {k : BLSSignature} {tail : Signatures} (v : (header o).Valid)
    (atSlot : (header o).Cursor o.mem i k tail)
    (regs : Registers o i side s) (pc : s.pc = o.pc + 206#64)
    : Rotated o i side tail s (rotate s) := by
  obtain ⟨dst,idx,cnt,left,right,stk,mem,addr⟩ := exchange_effect s
  change (execute exchange s).reg 19#5 = s.reg 19#5 at idx
  change (execute exchange s).reg 22#5 = s.reg 21#5 at right
  change (execute exchange s).reg 20#5 = s.reg 20#5 at cnt
  obtain ⟨idx',cnt',dst',left',right',mem',stk',addr'⟩ :=
    iterate_effect (execute exchange s)
  have sub := (header o).remaining_succ atSlot.inside
  refine ⟨⟨stk'.trans (stk.trans regs.stack),dst'.trans (dst.trans regs.destination),
    ?_,?_,left'.trans (left.trans regs.right),?_⟩,mem'.trans mem,?_⟩
  · rw [rotate,idx',idx,regs.cursor,Header.slot_succ]
  · rw [rotate,cnt',cnt,regs.count,sub]
  · rw [rotate,right',right,regs.left,Bool.not_not]
  · rw [rotate,addr',addr,pc,cnt,regs.count,sub]
    simp only [atSlot.finished v]
    split <;> simp only [BitVec.add_assoc] <;> rfl

#print axioms rotate_effect

end Crypto.BlsAggregate.RISCV64

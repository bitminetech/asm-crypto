import Proofs.BlsAggregate.ARMPrepare
import Proofs.BlsAggregate.ARMIterate
import Proofs.BlsAggregate.ARMExchange
import Proofs.BlsAggregate.Cursor

set_option maxRecDepth 19000
set_option maxHeartbeats 2400000
namespace Crypto.BlsAggregate.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open EthLib.Cryptography.Bls (BLSSignature)

def rotate (s : State) := runDecoded iterate (runDecoded exchange s)

structure Rotated (o : State) (i : Nat) (side : Bool) (tail : Signatures) (s t : State) : Prop where
  regs : Registers o (i+1) (!side) t
  memory : t.mem = s.mem
  pc : t.pc = o.pc + if tail = [] then 244#64 else 188#64
  live : t.status = s.status

theorem rotate_effect {o s : State} {i : Nat} {side : Bool}
    {k : BLSSignature} {tail : Signatures} (v : (header o).Valid)
    (atSlot : (header o).Cursor o.mem i k tail)
    (regs : Registers o i side s) (pc : s.pc = o.pc + 220#64)
    : Rotated o i side tail s (rotate s) := by
  obtain ⟨dst,idx,cnt,left,right,stk,mem,running,addr⟩ := exchange_effect s
  obtain ⟨idx',cnt',dst',left',right',mem',stk',running',addr'⟩ :=
    iterate_effect (runDecoded exchange s)
  have sub := (header o).remaining_succ atSlot.inside
  refine ⟨⟨stk'.trans (stk.trans regs.stack),dst'.trans (dst.trans regs.destination),
    ?_,?_,left'.trans (left.trans regs.right),?_⟩,mem'.trans mem,?_,running'.trans running⟩
  · rw [rotate,idx',idx,regs.cursor,Header.slot_succ]
  · rw [rotate,cnt',cnt,regs.count,sub]
  · rw [rotate,right',right,regs.left,Bool.not_not]
  · rw [rotate,addr',addr,pc,cnt,regs.count,sub]
    simp only [atSlot.finished v]
    split <;> simp only [BitVec.add_assoc] <;> rfl

#print axioms rotate_effect

end Crypto.BlsAggregate.ARM64

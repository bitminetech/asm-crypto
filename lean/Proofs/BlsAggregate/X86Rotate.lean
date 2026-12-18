import Proofs.BlsAggregate.X86Prepare
import Proofs.BlsAggregate.X86Iterate
import Proofs.BlsAggregate.X86Exchange
import Proofs.BlsAggregate.Cursor

set_option maxRecDepth 19000
set_option maxHeartbeats 2400000
namespace Crypto.BlsAggregate.X86_64
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open EthLib.Cryptography.Bls (BLSSignature)

def rotate (s : Cpu) := execute iterate (execute exchange s)

structure Rotated (o : Cpu) (i : Nat) (side : Bool) (tail : Signatures) (s t : Cpu) : Prop where
  regs : Registers o (i+1) (!side) t
  memory : t.mem = s.mem
  pc : t.rip = o.rip + if tail = [] then 407#64 else 354#64
  live : t.ms = none

theorem rotate_effect {o s : Cpu} {i : Nat} {side : Bool}
    {k : BLSSignature} {tail : Signatures} (v : (header o).Valid)
    (atSlot : (header o).Cursor (byteView o.mem) i k tail)
    (regs : Registers o i side s) (pc : s.rip = o.rip + 394#64)
    (live : s.ms = none) (target : canonical (o.rip + 354#64) = true)
    : Rotated o i side tail s (rotate s) := by
  obtain ⟨dst,idx,cnt,left,right,stk,mem,running,addr⟩ := exchange_effect s live
  have back : canonical ((execute exchange s).rip + (-43#64)) = true := by
    rw [addr,pc,BitVec.add_assoc,BitVec.add_assoc]
    exact target
  obtain ⟨idx',cnt',dst',left',right',mem',stk',running',addr'⟩ :=
    iterate_effect (execute exchange s) running back
  have sub := (header o).remaining_succ atSlot.inside
  refine ⟨⟨stk'.trans (stk.trans regs.stack),dst'.trans (dst.trans regs.destination),
    ?_,?_,left'.trans (left.trans regs.right),?_⟩,mem'.trans mem,?_,running'⟩
  · rw [rotate,idx',idx,regs.cursor,Header.slot_succ]
  · rw [rotate,cnt',cnt,regs.count,sub]
  · rw [rotate,right',right,regs.left,Bool.not_not]
  · rw [rotate,addr',addr,pc,cnt,regs.count,sub]
    simp only [atSlot.finished v]
    split <;> simp only [BitVec.add_assoc] <;> rfl

#print axioms rotate_effect

end Crypto.BlsAggregate.X86_64

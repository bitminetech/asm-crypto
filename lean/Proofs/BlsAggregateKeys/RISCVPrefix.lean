import Proofs.BlsAggregateKeys.RISCVRound
import Proofs.BlsFp12Conjugate.CopyMemory

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)

def copied (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute repeatWord (copied s n)

structure Copied (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = copyWords s.mem (s.reg 13) (s.reg 12) n
  pc : t.pc = (if n = 18 then s.pc + 12#64 else s.pc)
  source : t.reg 12 = s.reg 12 + BitVec.ofNat 64 (8*n)
  target : t.reg 13 = s.reg 13 + BitVec.ofNat 64 (8*n)
  limit : t.reg 14 = s.reg 13 + 144#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 18 = s.reg 18
  key : t.reg 19 = s.reg 19
  count : t.reg 20 = s.reg 20

private theorem limit (n : Fin 18) (p : BitVec 64) :
    p + BitVec.ofNat 64 (8 * n.val) + 8#64 = p + 144#64 ↔ n.val + 1 = 18 := by
  rw [BitVec.add_assoc,BitVec.add_right_inj]
  revert n;decide +kernel

theorem copy_prefix (s : CPU) (stop : s.reg 14 = s.reg 13 + 144#64)
    (d : (copiedRegion (s.reg 13) 18).Valid) (r : (copiedRegion (s.reg 12) 18).Valid)
    (sep : (copiedRegion (s.reg 13) 18).Disjoint (copiedRegion (s.reg 12) 18))
    (n : Nat) (fits : n ≤ 18) : Copied s (copied s n) n := by
  induction n with
  | zero => exact ⟨rfl,rfl,by simp [copied],by simp [copied],stop,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have old := ih (by omega)
    obtain ⟨src,dst,lim,sp,out,key,count,mem,pc⟩ := repeat_effect (copied s n)
    refine ⟨?_,?_,?_,?_,lim.trans old.limit,sp.trans old.stack,out.trans old.output,
      key.trans old.key,count.trans old.count⟩
    · rw [copied,mem,old.source,old.target,old.memory,source_word _ _ _ _ _ 18 d r
        (.inr sep) le_rfl (by omega)]
      rfl
    · rw [copied,pc,old.pc,if_neg (by omega : n ≠ 18),old.target,old.limit]
      simp only [limit ⟨n,by omega⟩]
    · rw [copied,src,old.source,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [copied,dst,old.target,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

end Crypto.BlsAggregateKeys.RISCV64

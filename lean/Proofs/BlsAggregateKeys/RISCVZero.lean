import Proofs.BlsAggregateKeys.RISCVInstall

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)

set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

theorem zero_effect (s : CPU) :
    let t := execute zeroRound s
    t.reg 7 = s.reg 7 - 1#64 ∧ t.reg 30 = s.reg 30 + 8#64 ∧
    t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧
    t.mem = s.mem.write64 (s.reg 30) 0 ∧
    t.pc = (if s.reg 7 = 1#64 then s.pc + 12#64 else s.pc) := by
  have z (v : BitVec 64) : v + 18446744073709551615#64 = 0#64 ↔ v = 1#64 := by bv_omega
  by_cases h : s.regs[7] = 1#64
  all_goals simp (config := {decide := true}) [zeroRound,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,BitVec.add_assoc,
    BitVec.sub_eq_add_neg,z,h]

def cleared (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => execute zeroRound (cleared s n)

structure Cleared (s t : CPU) (n : Nat) : Prop where
  counter : t.reg 7 = BitVec.ofNat 64 (6 - n)
  target : t.reg 30 = s.reg 30 + BitVec.ofNat 64 (8 * n)
  stack : t.reg 2 = s.reg 2
  output : t.reg 18 = s.reg 18
  key : t.reg 19 = s.reg 19
  count : t.reg 20 = s.reg 20
  memory : t.mem = writeWords s.mem (s.reg 30) (fun _ => 0) n
  pc : t.pc = (if n = 6 then s.pc + 12#64 else s.pc)

theorem clear_effect (s : CPU) (num : s.reg 7 = 6#64) (n : Nat) (h : n ≤ 6) :
    Cleared s (cleared s n) n := by
  induction n with
  | zero => exact ⟨num,by simp [cleared],rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have old := ih (by omega)
    obtain ⟨a,b,c,d,e,f,m,p⟩ := zero_effect (cleared s n)
    have cnt (i : Fin 6) : BitVec.ofNat 64 (6 - i.val) - 1#64 = BitVec.ofNat 64 (6 - (i.val+1)) ∧
        (BitVec.ofNat 64 (6 - i.val) = 1#64 ↔ i.val+1 = 6) := by revert i;decide +kernel
    obtain ⟨dec,last⟩ := cnt ⟨n,by omega⟩
    refine ⟨?_,?_,c.trans old.stack,d.trans old.output,e.trans old.key,f.trans old.count,?_,?_⟩
    · rw [cleared,a,old.counter];exact dec
    · rw [cleared,b,old.target,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [cleared,m,old.target,old.memory];rfl
    · rw [cleared,p,old.counter,old.pc,if_neg (by omega : n ≠ 6)]
      change (BitVec.ofNat 64 (6 - n) = 1#64 ↔ n + 1 = 6) at last
      simp only [last]

def initZ (s : CPU) := cleared (execute setZ s) 6

theorem initZ_effect (s : CPU) :
    let t := initZ s
    t.mem = writeWords s.mem (s.reg 2#5+96#64) (fun _ => 0) 6 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 18#64 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 := by
  obtain ⟨dst,m,sp,pc,num,out,key,rem⟩ := clear_start s
  have g := clear_effect (execute setZ s) num 6 le_rfl
  refine ⟨?_,g.stack.trans sp,?_,g.output.trans out,g.key.trans key,g.count.trans rem⟩
  · rw [initZ,g.memory,m]
    exact congrArg (fun p => writeWords s.mem p (fun _ => 0) 6) dst
  · rw [initZ,g.pc,if_pos rfl,pc,BitVec.add_assoc];rfl

end Crypto.BlsAggregateKeys.RISCV64

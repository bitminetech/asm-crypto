import Proofs.BlsMillerAdd.RISCVCode
import Proofs.BlsMillerAdd.Interleave
import Proofs.BlsG2Add.RISCVFill

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_write reg_put reg_zero reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar execute_append)
open Crypto.BlsG2Double.RISCV64 (loop)
open Crypto.BlsG2Add.RISCV64 (count_last)

private theorem goes {s : CPU} {r : Reg} {d : Addr} {width : Nat}
    (zero : s.reg 0#5 = 0#64) :
    (scalar (.branch .ne r 0#5 d) width).step s =
      {s with pc := if s.reg r = 0#64 then s.pc+BitVec.ofNat 64 width else s.pc+d} := by
  by_cases done : s.reg r = 0#64 <;>
    simp [scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,zero,done,CPU.advance]

private theorem one_body (s : CPU) :
    let t := execute (oneCycle.take 6) s
    t.mem = (s.mem.write64 (s.reg 10#5) (s.mem.read64 (s.reg 11#5))).write64 (s.reg 10#5 + 48#64) 0 ∧ t.reg 11#5 = s.reg 11#5+8#64 ∧ t.reg 10#5 = s.reg 10#5+8#64 ∧
    t.reg 12#5 = s.reg 12#5-1#64 ∧ t.pc = s.pc+14#64 := by
  simp [oneCycle,scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    Crypto.RISCV64.Width.load,reg_write,reg_put,reg_advance,pc_put,pc_advance,
    BitVec.add_assoc,BitVec.sub_eq_add_neg]

private theorem one_end (s t : CPU)
    (h : t.mem = (s.mem.write64 (s.reg 10#5) (s.mem.read64 (s.reg 11#5))).write64 (s.reg 10#5 + 48#64) 0 ∧ t.reg 11#5 = s.reg 11#5+8#64 ∧ t.reg 10#5 = s.reg 10#5+8#64 ∧
      t.reg 12#5 = s.reg 12#5-1#64 ∧ t.pc = s.pc+14#64) :
    let out := (scalar (.branch .ne 12#5 0#5 (-14#64)) 2).step t
    out.mem = (s.mem.write64 (s.reg 10#5) (s.mem.read64 (s.reg 11#5))).write64 (s.reg 10#5 + 48#64) 0 ∧ out.reg 11#5 = s.reg 11#5+8#64 ∧ out.reg 10#5 = s.reg 10#5+8#64 ∧
    out.reg 12#5 = s.reg 12#5-1#64 ∧ out.pc = if s.reg 12#5 = 1#64 then s.pc+16#64 else s.pc := by
  have done : t.reg 12#5 = 0#64 ↔ s.reg 12#5 = 1#64 := by rw [h.2.2.2.1]; bv_omega
  dsimp only
  rw [goes (reg_zero t)]
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  change (if t.reg 12#5 = 0#64 then t.pc+2#64 else t.pc+(-14#64)) = _
  rw [h.2.2.2.2]
  by_cases last : s.reg 12#5 = 1#64
  · simp only [if_pos (done.mpr last),if_pos last,BitVec.add_assoc]
    rfl
  · simp only [if_neg (fun x => last (done.mp x)),if_neg last,BitVec.add_assoc]
    rw [show 14#64 + (-14#64) = 0#64 from rfl,BitVec.add_zero]

theorem one_step (s : CPU) :
    let t := execute oneCycle s
    t.mem = (s.mem.write64 (s.reg 10#5) (s.mem.read64 (s.reg 11#5))).write64 (s.reg 10#5 + 48#64) 0 ∧ t.reg 11#5 = s.reg 11#5+8#64 ∧ t.reg 10#5 = s.reg 10#5+8#64 ∧
    t.reg 12#5 = s.reg 12#5-1#64 ∧ t.pc = if s.reg 12#5 = 1#64 then s.pc+16#64 else s.pc := by
  have parts : oneCycle = oneCycle.take 6 ++ [scalar (.branch .ne 12#5 0#5 (-14#64)) 2] := rfl
  dsimp only
  rw [parts,execute_append]
  exact one_end s _ (one_body s)


structure Filling (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = fill s.mem (s.reg 10#5) (s.reg 11#5) n
  source : t.reg 11#5 = s.reg 11#5 + BitVec.ofNat 64 (8*n)
  target : t.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 (8*n)
  count : t.reg 12#5 = s.reg 12#5 - BitVec.ofNat 64 n
  pc : t.pc = if n = 6 then s.pc + 16#64 else s.pc

theorem fill_progress (s : CPU) (pool : Pool s.mem (s.reg 10#5) (s.reg 11#5))
    (count : s.reg 12#5 = 6#64) (n : Nat) (fits : n ≤ 6) :
    Filling s (loop oneCycle n s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [loop], by simp [loop], by simp [loop], rfl⟩
  | succ n ih =>
    let prior := loop oneCycle n s
    have old := ih (by omega)
    obtain ⟨mem,read,write,remaining,loc⟩ := one_step prior
    have here : prior.pc = s.pc := by simpa only [if_neg (by omega : n ≠ 6)] using old.pc
    have last : prior.reg 12#5 = 1#64 ↔ n+1 = 6 := by
      rw [old.count,count]
      exact count_last (by decide) (by omega)
    change Filling s (execute oneCycle prior) (n+1)
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [mem,old.memory,old.source,old.target,pool.read n (by omega)]
      exact interleave _ _ _ n (by omega)
    · rw [read,old.source,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [write,old.target,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [remaining,old.count,BitVec.sub_sub,BitVec.ofNat_add]
    · rw [loc,here]
      by_cases final : n+1 = 6
      · rw [if_pos (last.mpr final),if_pos final]
      · rw [if_neg (fun h => final (last.mp h)),if_neg final]

#print axioms one_step
#print axioms fill_progress

end Crypto.BlsMillerAdd.RISCV64

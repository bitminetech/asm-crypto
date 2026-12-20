import Proofs.BlsFastAggregateVerifyCached.RISCVInstall

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem zero_effect (s : CPU) :
    let t := execute zeroRound s
    t.reg 7 = s.reg 7 - 1#64 ∧ t.reg 30 = s.reg 30 + 8#64 ∧
    t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧
    t.mem = s.mem.write64 (s.reg 30) 0 ∧
    t.pc = (if s.reg 7 = 1#64 then s.pc + 12#64 else s.pc) := by
  have z (v : BitVec 64) : v + 18446744073709551615#64 = 0#64 ↔ v = 1#64 := by
    constructor
    · intro h
      have e := congrArg BitVec.toNat h
      rw [BitVec.toNat_add] at e
      apply BitVec.eq_of_toNat_eq
      have lt := v.isLt
      simp only [BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod] at e lt ⊢
      omega
    · rintro rfl
      decide
  by_cases h : s.regs[7] = 1#64
  all_goals simp (config := {decide := true}) [zeroRound,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,BitVec.add_assoc,
    BitVec.sub_eq_add_neg,z,h]

def zeroPrefix (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => execute zeroRound (zeroPrefix s n)

structure Zeroed (s t : CPU) (n : Nat) : Prop where
  counter : t.reg 7 = BitVec.ofNat 64 (6 - n)
  target : t.reg 30 = s.reg 30 + BitVec.ofNat 64 (8 * n)
  stack : t.reg 2 = s.reg 2
  output : t.reg 18 = s.reg 18
  key : t.reg 19 = s.reg 19
  count : t.reg 20 = s.reg 20
  memory : t.mem = writeWords s.mem (s.reg 30) (fun _ => 0) n
  pc : t.pc = (if n = 6 then s.pc + 12#64 else s.pc)

theorem clear_effect (s : CPU) (num : s.reg 7 = 6#64) (n : Nat) (h : n ≤ 6) :
    Zeroed s (zeroPrefix s n) n := by
  induction n with
  | zero => exact ⟨num,by simp [zeroPrefix],rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have old := ih (by omega)
    obtain ⟨a,b,c,d,e,f,m,p⟩ := zero_effect (zeroPrefix s n)
    have cnt (i : Fin 6) : BitVec.ofNat 64 (6 - i.val) - 1#64 = BitVec.ofNat 64 (6 - (i.val+1)) ∧
        (BitVec.ofNat 64 (6 - i.val) = 1#64 ↔ i.val+1 = 6) := by revert i;decide +kernel
    obtain ⟨dec,last⟩ := cnt ⟨n,by omega⟩
    refine ⟨?_,?_,c.trans old.stack,d.trans old.output,e.trans old.key,f.trans old.count,?_,?_⟩
    · rw [zeroPrefix,a,old.counter];exact dec
    · rw [zeroPrefix,b,old.target,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [zeroPrefix,m,old.target,old.memory];rfl
    · rw [zeroPrefix,p,old.counter,old.pc,if_neg (by omega : n ≠ 6)]
      change (BitVec.ofNat 64 (6 - n) = 1#64 ↔ n + 1 = 6) at last
      simp only [last]



private theorem branch_reg (s : CPU) (i : Crypto.RISCV64.Reg) :
    ((scalar (.branch .ne 7 0 (-8)) 4).step s).reg i = s.reg i := by
  change (if Crypto.RISCV64.Branch.ne.taken (s.reg 7) (s.reg 0) then
    {s with pc := s.pc + (-8)} else s.advance 4).reg i = _
  split <;> simp [CPU.reg,CPU.advance]

private theorem zero_reg (t : CPU) (i : Crypto.RISCV64.Reg)
    (hz : i ≠ 0#5) (h : i ≠ 7#5) (g : i ≠ 30#5) :
    (execute zeroRound t).reg i = t.reg i := by
  simp only [execute,zeroRound,List.foldl_cons,List.foldl_nil,branch_reg]
  simp (config := {decide := true}) [Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_advance,Crypto.RISCV64.reg_put,h,g,hz]

theorem zero_working (s : CPU) (n : Nat) : Working s (zeroPrefix s n) (s.reg 18#5) := by
  induction n with
  | zero => constructor <;> rfl
  | succ n ih =>
    rw [zeroPrefix]
    apply ih.trans
    constructor <;> exact zero_reg _ _ (by decide) (by decide) (by decide)

def initZ (s : CPU) := zeroPrefix (execute startZ s) 6

theorem initZ_effect (s : CPU) :
    let t := initZ s
    t.mem = writeWords s.mem (s.reg 2#5+96#64) (fun _ => 0) 6 ∧
    t.pc = s.pc + 18#64 ∧ Working s t (s.reg 18#5) := by
  have h := startZ_effect s
  have g := clear_effect _ h.count 6 le_rfl
  refine ⟨?_,?_,h.toWorking.trans (zero_working _ 6)⟩
  · rw [initZ,g.memory,h.mem]
    exact congrArg (fun p => writeWords s.mem p (fun _ => 0) 6) h.ptr
  · rw [initZ,g.pc,if_pos rfl,h.pc,BitVec.add_assoc];rfl

#print axioms zero_effect
#print axioms clear_effect
#print axioms zero_working
#print axioms initZ_effect

end Crypto.BlsFastAggregateVerifyCached.RISCV64

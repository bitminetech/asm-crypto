import Proofs.KzgFk20.RISCVPadWord
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4800000

open Crypto.RISCV64 (Access)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
variable {s t : CPU}

def branch (v : Addr) : Op := scalar (.branch .ne 7 0 v) 4

def newPC (s : CPU) (a : Addr) : CPU := {s with pc := a}
theorem reg_pc (s : CPU) (a : Addr) (j : BitVec 5) : (newPC s a).reg j = s.reg j := rfl
theorem mem_pc (s : CPU) (a : Addr) : (newPC s a).mem = s.mem := rfl
theorem pc_pc (s : CPU) (a : Addr) : (newPC s a).pc = a := rfl

theorem branch_step (s : CPU) (v : Addr) :
    (branch v).step s =
      newPC s (if s.reg 7#5 ≠ 0#64 then s.pc + v else s.pc + 4#64) := by
  simp [newPC,CPU.reg,branch,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,CPU.advance]
  all_goals split <;> simp_all

theorem copyX_grants
    (r : s.mem.canRead (s.reg 29#5) 8 = true) (ra : (s.reg 29#5).toNat % 8 = 0)
    (w : s.mem.canWrite (s.reg 30#5) 8 = true) (wa : (s.reg 30#5).toNat % 8 = 0) : DataGrants copyX s := by
  rw [copyX_bytes]
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,trivial⟩
  all_goals simp (config := {decide := true}) [Access.permitted,Crypto.RISCV64.Width.bytes,r,w,ra,wa,observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem copyX_public (pc : s.pc = t.pc)
    (a : s.reg 29#5 = t.reg 29#5) (b : s.reg 30#5 = t.reg 30#5) :
    observations copyX s = observations copyX t ∧ (observations copyX s).length = 6 := by
  simp (config := {decide := true}) [copyX_bytes,copyXOps,pc,a,b,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]


theorem copyX_effect (s : CPU) :
    let t := execute copyX s
    CopyKept s t ∧ t.reg 14#5 = s.reg 14#5 ∧
    t.mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5)) ∧
    t.reg 29#5 = s.reg 29#5 + 8#64 ∧
    t.reg 30#5 = s.reg 30#5 + 8#64 ∧ t.reg 7#5 = s.reg 7#5 - 1#64 ∧
    t.pc = (if s.reg 7#5 - 1#64 ≠ 0#64 then s.pc else s.pc + 18#64) := by
  have parts : copyX = copyXOps.take 5 ++ [branch (-14#64)] := by decide +kernel
  have regP (s : CPU) (a : Addr) (j : BitVec 5) : ({s with pc := a} : CPU).reg j = s.reg j := rfl
  simp only [CopyKept,parts,execute,List.foldl_append,List.foldl_cons,List.foldl_nil,branch_step,reg_pc,mem_pc,pc_pc]
  have regW (s : CPU) (a : Arm64.Memory) (j : BitVec 5) : (s.write a).reg j = s.reg j := rfl
  have memW (s : CPU) (a : Arm64.Memory) : (s.write a).mem = a := rfl
  have pcW (s : CPU) (a : Arm64.Memory) : (s.write a).pc = s.pc := rfl
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,CopyKept,regP,List.take_succ_cons,List.take_zero,copyX_bytes,copyXOps,Crypto.RISCV64.Branch.taken,Crypto.RISCV64.Width.load,pcW,memW,regW,Crypto.RISCV64.Width.store,
    execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    List.foldl_cons,List.foldl_nil,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.pc_put,Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_advance,Crypto.RISCV64.memory_advance,BitVec.add_assoc,
    if_neg,if_pos,BitVec.add_zero,BitVec.zero_add,BitVec.sub_eq_add_neg,
    and_true,true_and]
  all_goals try simp [BitVec.sub_eq_add_neg]
  all_goals try rfl

theorem zeroZ_grants
    (w : s.mem.canWrite (s.reg 30#5) 8 = true) (wa : (s.reg 30#5).toNat % 8 = 0) : DataGrants zeroZ s := by
  rw [zeroZ_bytes]
  refine ⟨?_,rfl,rfl,rfl,trivial⟩
  all_goals simp (config := {decide := true}) [Access.permitted,Crypto.RISCV64.Width.bytes,w,wa,observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem zeroZ_public (pc : s.pc = t.pc)
    (b : s.reg 30#5 = t.reg 30#5) :
    observations zeroZ s = observations zeroZ t ∧ (observations zeroZ s).length = 4 := by
  simp (config := {decide := true}) [zeroZ_bytes,zeroZOps,pc,b,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]


theorem zeroZ_effect (s : CPU) :
    let t := execute zeroZ s
    CopyKept s t ∧ t.reg 14#5 = s.reg 14#5 ∧
    t.mem = s.mem.write64 (s.reg 30#5) 0#64 ∧
    t.reg 29#5 = s.reg 29#5 ∧
    t.reg 30#5 = s.reg 30#5 + 8#64 ∧ t.reg 7#5 = s.reg 7#5 - 1#64 ∧
    t.pc = (if s.reg 7#5 - 1#64 ≠ 0#64 then s.pc else s.pc + 12#64) := by
  have parts : zeroZ = zeroZOps.take 3 ++ [branch (-8#64)] := by decide +kernel
  have regP (s : CPU) (a : Addr) (j : BitVec 5) : ({s with pc := a} : CPU).reg j = s.reg j := rfl
  simp only [CopyKept,parts,execute,List.foldl_append,List.foldl_cons,List.foldl_nil,branch_step,reg_pc,mem_pc,pc_pc]
  have regW (s : CPU) (a : Arm64.Memory) (j : BitVec 5) : (s.write a).reg j = s.reg j := rfl
  have memW (s : CPU) (a : Arm64.Memory) : (s.write a).mem = a := rfl
  have pcW (s : CPU) (a : Arm64.Memory) : (s.write a).pc = s.pc := rfl
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,CopyKept,regP,List.take_succ_cons,List.take_zero,zeroZ_bytes,zeroZOps,Crypto.RISCV64.Branch.taken,Crypto.RISCV64.Width.load,pcW,memW,regW,Crypto.RISCV64.Width.store,
    execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    List.foldl_cons,List.foldl_nil,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.pc_put,Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_advance,Crypto.RISCV64.memory_advance,BitVec.add_assoc,
    if_neg,if_pos,BitVec.add_zero,BitVec.zero_add,BitVec.sub_eq_add_neg,
    and_true,true_and]
  all_goals try simp [BitVec.sub_eq_add_neg]
  all_goals try rfl

end Crypto.Kzg.Fk20.RISCV64

import Proofs.KzgFk20.RISCVOperations
import Proofs.KzgFk20.Headers

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

theorem linearArgs_effect (s : CPU) :
    let u := execute linearArgs s
    u.reg 10#5 = s.reg 9#5 + 589824#64 ∧
    u.reg 11#5 = s.reg 18#5 + (s.reg 23#5 <<< 11) ∧
    u.reg 12#5 = s.reg 19#5 + 548864#64 ∧
    u.reg 13#5 = s.reg 19#5 + 548872#64 ∧
    u.reg 14#5 = s.reg 22#5 + (s.reg 23#5 - 1#64) * 144#64 ∧
    u.pc = s.pc + 76#64 ∧
    u.mem = (s.mem.write64 (s.reg 19#5 + 548864#64) (4096#64 - (s.reg 23#5 <<< 6))).write64 (s.reg 19#5 + 548872#64) (37160#64 + ((4096#64 - (s.reg 23#5 <<< 6)) <<< 5)) ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = s.reg 23#5 := by
  have regW (s : CPU) (a : Arm64.Memory) (j : BitVec 5) : (s.write a).reg j = s.reg j := rfl
  have memW (s : CPU) (a : Arm64.Memory) : (s.write a).mem = a := rfl
  have pcW (s : CPU) (a : Arm64.Memory) : (s.write a).pc = s.pc := rfl
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,linearArgs_bytes,linearArgsOps,pcW,memW,regW,Crypto.RISCV64.Width.store,
    execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    List.foldl_cons,List.foldl_nil,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.pc_put,Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_advance,Crypto.RISCV64.memory_advance,BitVec.add_assoc,
    if_neg,if_pos,BitVec.add_zero,BitVec.zero_add,BitVec.sub_eq_add_neg,
    and_true,true_and]
  all_goals try simp [BitVec.add_comm,BitVec.sub_eq_add_neg]
  rw [← BitVec.add_assoc 36864#64 296#64]
  rfl
end Crypto.Kzg.Fk20.RISCV64

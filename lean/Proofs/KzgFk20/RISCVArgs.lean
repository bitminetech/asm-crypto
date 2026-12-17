import Proofs.KzgFk20.RISCVLinearArgs
import Proofs.KzgFk20.Headers

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

open Crypto.Kzg.Fk20.Image

theorem shiftStart_effect (s : CPU) :
    let u := execute shiftStart s
    u.pc = s.pc + 10#64 ∧
    u.mem = s.mem ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 19#5 + 524288#64 ∧
    u.reg 23#5 = 1#64 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,shiftStart_bytes,shiftStartOps,riscvOrderDelta,riscvCountDelta,riscvStrideDelta,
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
  all_goals rfl

theorem padStart_effect (s : CPU) :
    let u := execute padStart s
    u.pc = s.pc + 4#64 ∧
    u.mem = s.mem ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = 63#64 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,padStart_bytes,padStartOps,riscvOrderDelta,riscvCountDelta,riscvStrideDelta,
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
  all_goals rfl

theorem proofStart_effect (s : CPU) :
    let u := execute proofStart s
    u.pc = s.pc + 2#64 ∧
    u.mem = s.mem ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = 0#64 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,proofStart_bytes,proofStartOps,riscvOrderDelta,riscvCountDelta,riscvStrideDelta,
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
  all_goals rfl

theorem rootsArgs_effect (s : CPU) :
    let u := execute rootsArgs s
    u.reg 10#5 = s.pc + BitVec.ofInt 64 (riscvOrderDelta - 266) ∧
    u.reg 11#5 = s.reg 19#5 + 542720#64 ∧
    u.pc = s.pc + 22#64 ∧
    u.mem = s.mem ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = s.reg 23#5 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,rootsArgs_bytes,rootsArgsOps,riscvOrderDelta,riscvCountDelta,riscvStrideDelta,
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
  all_goals rfl

theorem fftArgs_effect (s : CPU) :
    let u := execute fftArgs s
    u.reg 10#5 = s.reg 22#5 ∧
    u.reg 11#5 = s.pc + BitVec.ofInt 64 (riscvCountDelta - 292) ∧
    u.reg 12#5 = s.reg 19#5 + 542720#64 ∧
    u.pc = s.pc + 22#64 ∧
    u.mem = s.mem ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = s.reg 23#5 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,fftArgs_bytes,fftArgsOps,riscvOrderDelta,riscvCountDelta,riscvStrideDelta,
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
  all_goals rfl

theorem reversalArgs_effect (s : CPU) :
    let u := execute reversalArgs s
    u.reg 10#5 = s.reg 22#5 ∧
    u.reg 11#5 = s.pc + BitVec.ofInt 64 (riscvCountDelta - 318) ∧
    u.reg 12#5 = s.pc + BitVec.ofInt 64 (riscvStrideDelta - 318) ∧
    u.pc = s.pc + 18#64 ∧
    u.mem = s.mem ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = s.reg 23#5 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,reversalArgs_bytes,reversalArgsOps,riscvOrderDelta,riscvCountDelta,riscvStrideDelta,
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
  all_goals rfl

theorem compressArgs_effect (s : CPU) :
    let u := execute compressArgs s
    u.reg 10#5 = s.reg 22#5 + s.reg 23#5 * 144#64 ∧
    u.reg 11#5 = s.reg 21#5 + s.reg 23#5 * 48#64 ∧
    u.pc = s.pc + 20#64 ∧
    u.mem = s.mem ∧
    u.reg 2#5 = s.reg 2#5 ∧
    True ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = s.reg 23#5 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,compressArgs_bytes,compressArgsOps,riscvOrderDelta,riscvCountDelta,riscvStrideDelta,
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
  all_goals rfl

end Crypto.Kzg.Fk20.RISCV64

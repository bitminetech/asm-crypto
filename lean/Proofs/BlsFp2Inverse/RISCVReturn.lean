import Proofs.BlsFp2Inverse.RISCVStage

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg reg_put reg_zero reg_advance memory_advance memory_put)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.HMACSHA256.RISCV64 (aligned_link)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem addi_step (s : CPU) (dst src : Reg) (imm : Addr) (width : Nat) :
    (addImmediate dst src imm width).step s = (s.advance width).put dst (s.reg src + imm) := rfl

private theorem load_step (s : CPU) (reg : Reg) (off : Addr) :
    (Op.core (scalar (.load .double reg 2 off) 2)).step s =
      (s.advance 2).put reg (s.mem.read64 (s.reg 2 + off)) := rfl

private theorem ret_step (s : CPU) :
    (Op.core (scalar .ret 2)).step s = {s with pc := s.reg 1 &&& ~~~(1#64)} := rfl

private theorem return_register (s : CPU) (r : Reg) :
    ({s with pc := s.reg 1 &&& ~~~(1#64)} : CPU).reg r = s.reg r := rfl

structure DecodedReturn (s t : CPU) : Prop where
  output : t.reg 10 = 0#64
  stack : t.reg 2 = s.reg 2 + 128#64
  pc : t.pc = s.mem.read64 (s.reg 2 + 96#64) &&& ~~~(1#64)
  link : t.reg 1 = s.mem.read64 (s.reg 2 + 96#64)
  reg9 : t.reg 9 = s.mem.read64 (s.reg 2 + 104#64)
  reg18 : t.reg 18 = s.mem.read64 (s.reg 2 + 112#64)
  memory : t.mem = s.mem

theorem return_effect (s : CPU) : DecodedReturn s (runDecoded leave s) := by
  constructor <;> simp (config := {decide := true}) only [leave, runDecoded, List.foldl_cons, List.foldl_nil,
    addi_step, load_step, ret_step, return_register, reg_put, reg_zero, reg_advance, memory_advance,
    memory_put, if_pos, if_neg, BitVec.zero_add, BitVec.add_zero]
  all_goals simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance]

theorem leave_other_reg (s : CPU) (r : Reg) (held : r ∈ abiRegs) (s1 : r ≠ 9#5) (s2 : r ≠ 18#5) :
    (runDecoded leave s).reg r = s.reg r := by
  have checked : ∀ r : Reg, r ∈ abiRegs → r ≠ 9#5 → r ≠ 18#5 →
      ∀ op ∈ leave, op.registerTarget ≠ some r := by decide +kernel
  exact run_keeps_register _ _ _ (checked r held s1 s2)

theorem enter_other_reg (s : CPU) (r : Reg) (held : r ∈ abiRegs) (s1 : r ≠ 9#5) (s2 : r ≠ 18#5) :
    (runDecoded enter s).reg r = s.reg r := by
  have checked : ∀ r : Reg, r ∈ abiRegs → r ≠ 9#5 → r ≠ 18#5 →
      ∀ op ∈ enter, op.registerTarget ≠ some r := by decide +kernel
  exact run_keeps_register _ _ _ (checked r held s1 s2)

end Crypto.BlsFp2Inverse.RISCV64

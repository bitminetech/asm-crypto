import Proofs.BlsFp2Inverse.RISCVCode
import Proofs.AES128CTR.RISCV64Transpose

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.RISCV64 (CPU Reg Addr reg_put reg_advance reg_write reg_zero pc_put pc_write pc_advance
  memory_put memory_write memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)

private theorem addi_step (s : CPU) (dst src : Reg) (imm : Addr) (width : Nat) :
    (addImmediate dst src imm width).step s = (s.advance width).put dst (s.reg src + imm) := rfl

private theorem move_step (s : CPU) (dst src : Reg) :
    (move dst src).step s = (s.advance 2).put dst (s.reg src) := by
  change (s.advance 2).put dst (s.reg 0 + s.reg src) = _
  rw [reg_zero]
  exact congrArg ((s.advance 2).put dst) (BitVec.zero_add (s.reg src))

private theorem store_step (s : CPU) (src : Reg) (offset : Addr) :
    (storeSlot src offset).step s =
      (s.advance 2).write (s.mem.write64 (s.reg 2#5 + offset) (s.reg src)) := rfl

def savedMemory (s : CPU) : Arm64.Memory :=
  let p := s.reg 2#5 - 128#64
  ((s.mem.write64 (p + 96#64) (s.reg 1#5)).write64 (p + 104#64) (s.reg 9#5)).write64
    (p + 112#64) (s.reg 18#5)

structure Captured (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 128#64
  input : t.reg 18#5 = s.reg 10#5
  output : t.reg 9#5 = s.reg 11#5
  pc : t.pc = s.pc + 12#64
  memory : t.mem = savedMemory s

private theorem memory_after_store (s : CPU) (src : Reg) (offset : Addr) :
    ((storeSlot src offset).step s).mem =
        s.mem.write64 (s.reg 2#5 + offset) (s.reg src) :=
  congrArg CPU.mem (store_step s src offset)

private theorem register_after_store (s : CPU) (src : Reg) (offset : Addr) (reg : Reg) :
    ((storeSlot src offset).step s).reg reg = s.reg reg :=
  (congrArg (fun out : CPU => out.reg reg) (store_step s src offset)).trans
    ((reg_write _ _ _).trans (reg_advance _ _ _))

private theorem pc_after_store (s : CPU) (src : Reg) (offset : Addr) :
    ((storeSlot src offset).step s).pc = s.pc + 2#64 :=
  (congrArg CPU.pc (store_step s src offset)).trans ((pc_write _ _).trans (pc_advance _ _))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem enter_effect (s : CPU) : Captured s (runDecoded enter s) := by
  constructor <;>
    simp only [enter, runDecoded, List.foldl_cons, List.foldl_nil]
  all_goals
    simp (config := {decide := true}) only [savedMemory, addi_step, move_step, memory_after_store,
      register_after_store, pc_after_store, reg_put, reg_advance, reg_write, pc_put, pc_write,
      pc_advance, memory_put, memory_write, memory_advance, if_pos, if_neg,
      BitVec.add_assoc, BitVec.sub_eq_add_neg]
  all_goals rfl

def resolved (s : CPU) : Slot → Addr
  | .input n => s.reg 18#5 + BitVec.ofNat 64 n
  | .temporary n => s.reg 2#5 + BitVec.ofNat 64 n
  | .output n => s.reg 9#5 + BitVec.ofNat 64 n

def setupOffset : Site → Nat
  | .squareReal => 12 | .squareImag => 22 | .norm => 36 | .invertNorm => 46
  | .real => 54 | .imagMagnitude => 64 | .imag => 76

def entered (site : Site) (s : CPU) : CPU := (call site).step (runDecoded (arguments site) s)

def target (site : Site) (base : Addr) := base + BitVec.ofInt 64 site.operation.rvDelta
def resume (site : Site) (base : Addr) := base + BitVec.ofNat 64 (site.rvOffset + 4)

structure Prepared (site : Site) (s t : CPU) : Prop where
  registers : ((List.zip [(10 : Reg), 11, 12] site.arguments).all fun (reg, slot) =>
    t.reg reg == resolved s slot) = true
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.rvOffset - setupOffset site)

set_option maxRecDepth 10000 in
theorem arguments_effect (site : Site) (s : CPU) :
    Prepared site s (runDecoded (arguments site) s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [arguments, Site.arguments, resolved, Site.rvOffset, setupOffset,
      address, runDecoded, addi_step, move_step, reg_put, reg_advance, pc_put, pc_advance, BitVec.add_assoc]

private theorem jal_step (site : Site) (s : CPU) :
    (call site).step s = {s.put 1 (s.pc + 4#64) with
      pc := s.pc + BitVec.ofInt 64 (site.operation.rvDelta - site.rvOffset)} := rfl

theorem call_effect (site : Site) (s : CPU) (base : Addr)
    (pc : s.pc = base + BitVec.ofNat 64 site.rvOffset) :
    (call site).step s = {s.put 1 (resume site base) with pc := target site base} := by
  rw [jal_step, pc, target, resume, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  cases site <;> rfl

end Crypto.BlsFp2Inverse.RISCV64

import Proofs.KzgRootsOfUnity.Qualified.RISCVRegisterFrame
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgRootsOfUnity.Qualified.ARMLoopControl

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64
open Crypto.Kzg.RootsOfUnity.Qualified.ARM64 (shift_position previous_address)

def afterGuard (s : CPU) := guard.step s
def calledProduct (s : CPU) :=
  runCode (loopArguments ++ [nearCall riscvMultiplyDelta riscvMultiplyCall]) (afterGuard s)
def afterLatch (s : CPU) := runCode advanceIndex s

theorem guard_effect (s : CPU) :
    afterGuard s = s.advance (if (s.reg 18#5).toNat ≤ (s.reg 19#5).toNat then 24 else 4) := by
  unfold afterGuard guard scalar Op.step Crypto.X25519.Invert.RISCV64.scalar Crypto.X25519.Invert.RISCV64.Op.step
  simp [Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, CPU.advance,
    BitVec.ult, Nat.not_lt]
  split <;> rfl

theorem guard_pc {base : Addr} {s : CPU} {i order : Nat}
    (pc : s.pc = base + 0xbc#64) (index : s.reg 19#5 = BitVec.ofNat 64 i)
    (size : s.reg 18#5 = BitVec.ofNat 64 order) (bound : i ≤ order) (fits : order ≤ 2 ^ 32) :
    (afterGuard s).pc = if i = order then base + 0xd4#64 else base + 0xc0#64 := by
  rw [guard_effect, pc_advance, size, index, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : order < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), pc]
  by_cases last : i = order
  · rw [if_pos (by omega : order ≤ i), if_pos last, BitVec.add_assoc]
    rfl
  · rw [if_neg (by omega : ¬order ≤ i), if_neg last, BitVec.add_assoc]
    rfl

private theorem multiply_arguments (s : CPU) :
    runCode loopArguments s =
      let dest := (s.reg 19#5 <<< 5) + s.reg 9#5
      (((s.put 12#5 dest).put 10#5 (dest - 32#64)).put 11#5 (s.reg 2#5 + 32#64)).advance 12 := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [loopArguments, runCode, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, zero, BitVec.sub_eq_add_neg]
  simp [CPU.advance, CPU.put, Vector.set_set, BitVec.add_assoc]

structure ProductArgs (base : Addr) (s t : CPU) (i : Nat) : Prop where
  pc : t.pc = multiplyBase base
  link : t.reg 1#5 = base + 0xd0#64
  stack : t.reg 2#5 = s.reg 2#5
  dest : t.reg 12#5 = (element (s.reg 9#5) i).base
  previous : t.reg 10#5 = (element (s.reg 9#5) (i - 1)).base
  root : t.reg 11#5 = s.reg 2#5 + 32#64
  memory : t.mem = s.mem
  kept : ∀ r ∈ ([9#5, 18#5, 19#5] : List Reg), t.reg r = s.reg r

private theorem call_mul_pc {base : Addr} {s : CPU} (pc : s.pc = base + 0xc0#64) :
    ((nearCall riscvMultiplyDelta riscvMultiplyCall).step (runCode loopArguments s)).pc = multiplyBase base := by
  rw [multiply_arguments]
  change s.pc + 12#64 + BitVec.ofInt 64 (riscvMultiplyDelta - riscvMultiplyCall) = _
  rw [pc, multiplyBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem product_args {base : Addr} {s : CPU} {i order : Nat} (pc : s.pc = base + 0xbc#64)
    (index : s.reg 19#5 = BitVec.ofNat 64 i) (size : s.reg 18#5 = BitVec.ofNat 64 order)
    (positive : 0 < i) (more : i < order) (fits : order ≤ 2 ^ 32) :
    ProductArgs base s (calledProduct s) i := by
  have branch := guard_pc pc index size more.le fits
  rw [if_neg more.ne] at branch
  let t := afterGuard s
  have shifted : t.reg 19#5 <<< 5 = BitVec.ofNat 64 (32 * i) := by
    dsimp only [t]
    rw [guard_effect, reg_advance, index, shift_position (more.le.trans fits)]
  have dest : (t.reg 19#5 <<< 5) + t.reg 9#5 = (element (s.reg 9#5) i).base := by
    rw [shifted]
    change BitVec.ofNat 64 (32 * i) + (afterGuard s).reg 9#5 = s.reg 9#5 + _
    rw [guard_effect, reg_advance, BitVec.add_comm]
  have old := previous_address (s.reg 9#5) positive
  have point : t.reg 2#5 = s.reg 2#5 := by rw [show t = afterGuard s from rfl, guard_effect, reg_advance]
  have mem : t.mem = s.mem := by rw [show t = afterGuard s from rfl, guard_effect, memory_advance]
  have destOld : (element (s.reg 9#5) i).base - 32#64 = (element (s.reg 9#5) (i - 1)).base := old
  have linked : calledProduct s = (nearCall riscvMultiplyDelta riscvMultiplyCall).step (runCode loopArguments t) := by
    rw [calledProduct, run_append]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [linked]
    exact call_mul_pc branch
  · rw [linked, near_call_reg, multiply_arguments]
    have placed : t.pc = base + 0xc0#64 := branch
    simp [placed, BitVec.add_assoc]
  · rw [linked, near_call_reg, multiply_arguments]
    simpa using point
  · rw [linked, near_call_reg, multiply_arguments]
    simpa using dest
  · rw [linked, near_call_reg, multiply_arguments]
    simp [dest, destOld]
  · rw [linked, near_call_reg, multiply_arguments]
    simp [point]
  · rw [linked, near_call_mem, multiply_arguments]
    exact mem
  · intro r used
    have kept : (afterGuard s).reg r = s.reg r := by rw [guard_effect, reg_advance]
    have code := kept_register (loopArguments ++ [nearCall riscvMultiplyDelta riscvMultiplyCall]) t r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl <;> exact (code (by decide +kernel)).trans kept

theorem latch_effect (s : CPU) :
    afterLatch s = {(s.put 19#5 (s.reg 19#5 + 1#64)) with pc := s.pc - 20#64} := by
  simp (config := {decide := true}) [afterLatch, advanceIndex, runCode, scalar, Op.step,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem latch_memory (s : CPU) : (afterLatch s).mem = s.mem := by rw [latch_effect]; rfl

theorem latch_pc (s : CPU) : (afterLatch s).pc = s.pc - 20#64 := by rw [latch_effect]

theorem latch_index (s : CPU) : (afterLatch s).reg 19#5 = s.reg 19#5 + 1#64 := by
  rw [latch_effect]
  change (s.put 19#5 (s.reg 19#5 + 1#64)).reg 19#5 = _
  simp

theorem loop_fragments :
    checkFragment .roots 0xbc [guard] = true ∧
    checkFragment .roots 0xc0 (loopArguments ++ [nearCall riscvMultiplyDelta riscvMultiplyCall]) = true ∧
    checkFragment .roots 0xd0 advanceIndex = true := by decide +kernel

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

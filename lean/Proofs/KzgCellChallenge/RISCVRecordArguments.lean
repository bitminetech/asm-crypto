import Proofs.KzgCellChallenge.RISCVControl
import Proofs.KzgCellChallenge.RISCVResources

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction Width Access)
open Crypto.RISCV64.CPU
open Crypto.Poly1305.RISCV64 (Op execute dataEvents)

set_option maxRecDepth 8192 in
theorem index_arguments (s : CPU) (cell : Bool)
    (scaled : cell = true → s.reg 7#5 = s.reg 23#5 <<< 3) :
    let out := execute (indexArgs cell) s
    out.pc = s.pc + (if cell then 10#64 else 14#64) ∧
      out.reg 14#5 = s.mem.read64 (selectedAddress s (if cell then 32#64 else 24#64)) ∧
      out.reg 7#5 = s.reg 23#5 <<< 3 ∧ out.reg 22#5 = s.reg 22#5 ∧ out.mem = s.mem := by
  cases cell <;>
    simp (config := {decide := true}) [indexArgs, selectedAddress, requestAddress, scalar, liftInstruction,
      execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Width.load, CPU.advance, CPU.put, CPU.write, BitVec.add_assoc, scaled]
  all_goals simp (config := {decide := true}) [CPU.reg, Vector.getElem_set]
  all_goals
    have eq : s.regs[7] = s.regs[23] <<< 3 := by
      simpa [CPU.reg] using scaled rfl
    simp [eq]

set_option maxRecDepth 8192 in
theorem cell_arguments (s : CPU) :
    let out := execute cellArgs s
    out.pc = s.pc + 16#64 ∧ out.reg 14#5 = requestAddress s 40#64 + (s.reg 23#5 <<< 11) ∧
      out.reg 15#5 = 2048#64 ∧ out.reg 22#5 = s.reg 22#5 + 16#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [cellArgs, requestAddress, scalar, liftInstruction,
    execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, CPU.advance, CPU.put, CPU.write, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  all_goals simp (config := {decide := true}) [CPU.reg, Vector.getElem_set]

set_option maxRecDepth 8192 in
theorem proof_arguments (s : CPU) :
    let out := execute proofArgs s
    out.pc = s.pc + 18#64 ∧ out.reg 14#5 = requestAddress s 48#64 + s.reg 23#5 * 48#64 ∧
      out.reg 15#5 = 48#64 ∧ out.reg 22#5 = s.reg 22#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [proofArgs, requestAddress, scalar, liftInstruction,
    execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, CPU.advance, CPU.put, CPU.write, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  all_goals simp (config := {decide := true}) [CPU.reg, Vector.getElem_set, BitVec.ofNat_mul]

set_option maxRecDepth 8192 in
theorem record_arg_events (s : CPU) (cell : Bool)
    (scaled : cell = true → s.reg 7#5 = s.reg 23#5 <<< 3) :
    dataEvents (indexArgs cell) s = [.read (s.reg 18#5 + (if cell then 32#64 else 24#64)) .double,
      .read (selectedAddress s (if cell then 32#64 else 24#64)) .double] ∧
    dataEvents cellArgs s = [.read (s.reg 18#5 + 40#64) .double] ∧
    dataEvents proofArgs s = [.read (s.reg 18#5 + 48#64) .double] := by
  cases cell <;>
    simp (config := {decide := true}) [dataEvents, indexArgs, cellArgs, proofArgs, selectedAddress,
      requestAddress, scalar, liftInstruction, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Width.load, CPU.advance, CPU.put, CPU.write, scaled]
  all_goals simp (config := {decide := true}) [CPU.reg, Vector.getElem_set]
  all_goals
    have eq : s.regs[7] = s.regs[23] <<< 3 := by
      simpa [CPU.reg] using scaled rfl
    simp [eq]

end Crypto.Kzg.CellChallenge.RISCV64

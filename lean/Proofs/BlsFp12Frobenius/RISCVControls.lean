import Proofs.BlsFp12Frobenius.RISCVCopy
import Proofs.BlsFp12Frobenius.RISCVAddresses

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Reg Addr reg_put reg_zero reg_advance memory_advance memory_put)
open Crypto.Poly1305.RISCV64 (align_link)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

@[local simp] private theorem reg_projection (s : CPU) (pc : Addr) (m : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs m).reg r = s.reg r := rfl

@[local simp] private theorem reg_after_put (s : CPU) (pc : Addr) (m : Arm64.Memory)
    (w r : Reg) (v : Addr) : (CPU.mk pc (s.put w v).regs m).reg r = (s.put w v).reg r := rfl

theorem copy_setup {base : Addr} {initial before start : CPU} (i : Fin 6)
    (ready : Addressed base initial before start i) :
    let out := run copySetup start
    out.pc = base + 74#64 ∧ out.mem = start.mem ∧ source out = laneAddr (input initial) i ∧
      target out = scratch initial ∧ out.reg 7#5 = 6#64 ∧
      Pointers base initial out i.val ∧ out.reg 21#5 = BitVec.ofNat 64 (96*i.val) ∧
      out.reg 22#5 = BitVec.ofNat 64 (degree i).val := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [run, copySetup, scalarOp, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_zero, reg_advance,
      memory_advance, memory_put, ready.pc, ready.pointers.work, ready.source, ready.offset, ready.degree,
      ready.pointers.result, ready.pointers.input, ready.pointers.table, ready.pointers.count, source, target, BitVec.add_assoc, show start.reg 0#5 = 0#64 from rfl]

private theorem link_step (s : CPU) (delta : Addr) :
    (Op.ordinary (.core (.core (.core (.jal 1#5 delta)) ))).step s =
      { s.put 1#5 (s.pc + 4#64) with pc := s.pc + delta } := rfl

private theorem link_read (s : CPU) (d : Addr) (r : Reg) (zero : r ≠ 0) (different : r ≠ 1#5) :
    ({ s.put 1#5 (s.pc + 4#64) with pc := s.pc + d }).reg r = s.reg r := by
  simp only [reg_after_put, reg_put, if_neg zero, if_neg different]

private theorem pointers_link {base : Addr} {s initial : CPU} {n : Nat} (known : Pointers base initial s n)
    (delta : Addr) : Pointers base initial ({ s.put 1#5 (s.pc + 4#64) with pc := s.pc + delta }) n := by
  constructor <;>
    simp (config := {decide := true}) [reg_put, known.result, known.input, known.table, known.work, known.count]

set_option maxRecDepth 100000 in
theorem negate_arguments {base : Addr} {initial s : CPU} (i : Fin 6)
    (p : Pointers base initial s i.val) (position : s.pc = base + 92#64)
    (sourceLane : s.reg 6#5 = laneAddr (input initial) i)
    (off : s.reg 21#5 = BitVec.ofNat 64 (96*i.val)) (power : s.reg 22#5 = BitVec.ofNat 64 (degree i).val) :
    let out := run (readyNegate ++ [callNegate]) s
    out.pc = base + BitVec.ofInt 64 riscvNegateDelta ∧ out.mem = s.mem ∧
      out.reg 1#5 = base + 102#64 ∧ out.reg 10#5 = scratch initial + 48#64 ∧
      out.reg 11#5 = laneAddr (input initial) i + 48#64 ∧ Pointers base initial out i.val ∧
      out.reg 21#5 = BitVec.ofNat 64 (96*i.val) ∧ out.reg 22#5 = BitVec.ofNat 64 (degree i).val := by
  let prep := run readyNegate s
  have advance : prep.pc = base + 98#64 := by
    simp [prep, run, readyNegate, scalarOp, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, position, BitVec.add_assoc]
  have kept (r : Reg) (different : r ≠ 10#5 ∧ r ≠ 11#5) : prep.reg r = s.reg r := by
    simp [prep, run, readyNegate, scalarOp, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, different.1, different.2]
    split <;> simp_all <;> rfl
  have dst : prep.reg 10#5 = scratch initial + 48#64 := by
    simp (config := {decide := true}) [prep, run, readyNegate, scalarOp, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, p.work]
  have src : prep.reg 11#5 = laneAddr (input initial) i + 48#64 := by
    simp (config := {decide := true}) [prep, run, readyNegate, scalarOp, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, sourceLane]
  have pointers : Pointers base initial prep i.val :=
    ⟨(kept _ (by decide)).trans p.result, (kept _ (by decide)).trans p.input, (kept _ (by decide)).trans p.table,
      (kept _ (by decide)).trans p.count, (kept _ (by decide)).trans p.work⟩
  let delta := BitVec.ofInt 64 (riscvNegateDelta - riscvNegateOffset)
  have route : run (readyNegate ++ [callNegate]) s =
      { prep.put 1#5 (prep.pc + 4#64) with pc := prep.pc + delta } := by
    rw [run_append]
    exact link_step prep delta
  dsimp only
  rw [route]
  refine ⟨?_, rfl, ?_, ?_, ?_, pointers_link pointers _, ?_, ?_⟩
  · have shift : 98#64 + delta = BitVec.ofInt 64 riscvNegateDelta := by decide +kernel
    change prep.pc + delta = _
    rw [advance, BitVec.add_assoc, shift]
  · rw [reg_after_put, reg_put]
    change prep.pc + 4#64 = _
    rw [advance, BitVec.add_assoc]
    rfl
  · exact (link_read prep delta _ (by decide) (by decide)).trans dst
  · exact (link_read prep delta _ (by decide) (by decide)).trans src
  · exact (link_read prep delta _ (by decide) (by decide)).trans ((kept 21#5 (by decide)).trans off)
  · exact (link_read prep delta _ (by decide) (by decide)).trans ((kept 22#5 (by decide)).trans power)

set_option maxRecDepth 100000 in
theorem multiply_arguments {base : Addr} {initial s : CPU} (i : Fin 6)
    (p : Pointers base initial s i.val) (position : s.pc = base + 102#64)
    (off : s.reg 21#5 = BitVec.ofNat 64 (96*i.val)) (power : s.reg 22#5 = BitVec.ofNat 64 (degree i).val) :
    let out := run (readyMultiply ++ [callMultiply]) s
    out.pc = base + BitVec.ofInt 64 riscvMultiplyDelta ∧ out.mem = s.mem ∧
      out.reg 1#5 = base + 122#64 ∧ out.reg 10#5 = laneAddr (output initial) i ∧
      out.reg 11#5 = scratch initial ∧ out.reg 12#5 = laneAddr (powers base) (degree i) ∧
      Pointers base initial out i.val := by
  let prep := run readyMultiply s
  have pc : prep.pc = base + 118#64 := by
    simp [prep, run, readyMultiply, scalarOp, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, position, BitVec.add_assoc]
  have kept (r : Reg) (different : r ≠ 5#5 ∧ r ≠ 12#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5) :
      prep.reg r = s.reg r := by
    simp [prep, run, readyMultiply, scalarOp, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, different.1, different.2.1, different.2.2.1, different.2.2.2]
    split <;> simp_all <;> rfl
  have pointers : Pointers base initial prep i.val :=
    ⟨(kept _ (by decide)).trans p.result, (kept _ (by decide)).trans p.input, (kept _ (by decide)).trans p.table,
      (kept _ (by decide)).trans p.count, (kept _ (by decide)).trans p.work⟩
  have zero : s.reg 0#5 = 0#64 := rfl
  have dst : prep.reg 10#5 = laneAddr (output initial) i := by
    simp (config := {decide := true}) [prep, run, readyMultiply, scalarOp, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, p.result, off, laneAddr]
  have src : prep.reg 11#5 = scratch initial := by
    simp (config := {decide := true}) [prep, run, readyMultiply, scalarOp, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, p.work, zero]
  have factor : prep.reg 12#5 = laneAddr (powers base) (degree i) := by
    fin_cases i <;>
      simp (config := {decide := true}) [prep, run, readyMultiply, scalarOp, Op.step,
        Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        reg_put, reg_advance, p.table, power, zero, laneAddr, degree, BitVec.add_comm]
  let delta := BitVec.ofInt 64 (riscvMultiplyDelta - riscvMultiplyOffset)
  have route : run (readyMultiply ++ [callMultiply]) s =
      { prep.put 1#5 (prep.pc + 4#64) with pc := prep.pc + delta } := by
    rw [run_append]
    exact link_step prep delta
  dsimp only
  rw [route]
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, pointers_link pointers _⟩
  · have shift : 118#64 + delta = BitVec.ofInt 64 riscvMultiplyDelta := by decide +kernel
    change prep.pc + delta = _
    rw [pc, BitVec.add_assoc, shift]
  · rw [reg_after_put, reg_put]
    change prep.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · exact (link_read prep delta _ (by decide) (by decide)).trans dst
  · exact (link_read prep delta _ (by decide) (by decide)).trans src
  · exact (link_read prep delta _ (by decide) (by decide)).trans factor

set_option maxRecDepth 48000 in
theorem count_effect {base : Addr} {initial s : CPU} (i : Fin 6)
    (p : Pointers base initial s i.val) (position : s.pc = base + 122#64) :
    let out := run count s
    out.pc = (if i.val + 1 = 6 then base + 130#64 else base + 42#64) ∧
      out.mem = s.mem ∧ Pointers base initial out (i.val+1) := by
  fin_cases i <;>
    (refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [run, count, scalarOp, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_zero, reg_advance,
      memory_advance, memory_put, position, p.count, p.result, p.input, p.table, p.work, BitVec.add_assoc])

end Crypto.BlsFp12Frobenius.RISCV64

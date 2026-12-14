import Proofs.KzgCellChallenge.RISCVMetadata
import Proofs.KzgCellChallenge.RISCVEndian

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction Width CPU.advance CPU.put CPU.write)
open Crypto.Poly1305.RISCV64 (Op execute checkFragment)

def domainCode : List Op := [
  scalar ⟨.auipc 6 8192, 4⟩, scalar ⟨.addi 6 6 (-1060#64), 4⟩,
  scalar ⟨.load .double 5 6 0, 4⟩, scalar ⟨.store .double 5 19 24, 4⟩,
  scalar ⟨.load .double 5 6 8, 4⟩, scalar ⟨.store .double 5 19 32, 4⟩,
  scalar ⟨.addi 5 0 16, 2⟩, scalar ⟨.slli 5 5 48, 2⟩, scalar ⟨.store .double 5 19 40, 4⟩,
  scalar ⟨.addi 5 0 64, 4⟩, scalar ⟨.slli 5 5 56, 2⟩, scalar ⟨.store .double 5 19 48, 4⟩]

def seedCode : List Op := [scalar ⟨.addi 22 19 72, 4⟩, scalar ⟨.addi 23 0 0, 2⟩]

theorem prefix_decode (image : Image) :
    checkFragment image.chunks 84 domainCode = true ∧ checkFragment image.chunks 254 seedCode = true := by
  cases image <;> decide +kernel

def domainPtr (s : CPU) : Addr := s.pc + 7132#64

def domainMemory (s : CPU) : Arm64.Memory :=
  let work := s.reg 19#5
  let src := domainPtr s
  let m := (s.mem.write64 (work + 24#64) (s.mem.read64 src)).write64
    (work + 32#64) ((s.mem.write64 (work + 24#64) (s.mem.read64 src)).read64 (src + 8#64))
  (m.write64 (work + 40#64) 0x0010000000000000#64).write64 (work + 48#64) 0x4000000000000000#64

def domainState (s : CPU) : CPU :=
  (((s.advance 42).put 6#5 (domainPtr s)).put 5#5 0x4000000000000000#64).write (domainMemory s)

def pointerStage (s : CPU) : CPU := (s.advance 8).put 6#5 (domainPtr s)

def literalsStage (s : CPU) : CPU :=
  let work := s.reg 19#5
  let src := s.reg 6#5
  let m := s.mem.write64 (work + 24#64) (s.mem.read64 src)
  let value := m.read64 (src + 8#64)
  ((s.advance 16).put 5#5 value).write (m.write64 (work + 32#64) value)

def constantsStage (s : CPU) : CPU :=
  let p := s.reg 19#5
  ((s.advance 18).put 5#5 0x4000000000000000#64).write
    ((s.mem.write64 (p + 40#64) 0x0010000000000000#64).write64 (p + 48#64) 0x4000000000000000#64)

set_option maxRecDepth 8192 in
theorem domain_pointer (s : CPU) : execute (domainCode.take 2) s = pointerStage s := by
  simp (config := {decide := true}) [domainCode, execute, pointerStage, domainPtr, scalar, liftInstruction,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.reg_advance, BitVec.add_assoc]
  simp [CPU.put, CPU.advance, BitVec.add_assoc, Vector.set_set]

set_option maxRecDepth 8192 in
theorem domain_literals (s : CPU) : execute ((domainCode.drop 2).take 4) s = literalsStage s := by
  simp (config := {decide := true}) [domainCode, execute, literalsStage, scalar, liftInstruction,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.load, Width.store]
  simp (config := {decide := true}) [CPU.advance, CPU.put, CPU.write, CPU.reg, Vector.set_set, Vector.getElem_set, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem domain_constants (s : CPU) : execute (domainCode.drop 6) s = constantsStage s := by
  simp (config := {decide := true}) [domainCode, execute, constantsStage, scalar, liftInstruction,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.store, Crypto.RISCV64.reg_zero]
  simp [CPU.advance, CPU.put, CPU.write, Vector.set_set, BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

set_option maxRecDepth 8192 in
theorem domain_effect (s : CPU) : execute domainCode s = domainState s := by
  rw [show domainCode = (domainCode.take 2 ++ (domainCode.drop 2).take 4) ++ domainCode.drop 6 from rfl,
    Crypto.Poly1305.RISCV64.execute_append, Crypto.Poly1305.RISCV64.execute_append,
    domain_pointer, domain_literals, domain_constants]
  simp (config := {decide := true}) [domainState, domainMemory, pointerStage, literalsStage, constantsStage,
    CPU.advance, CPU.put, CPU.write, CPU.reg, Vector.set_set, Vector.getElem_set, BitVec.add_assoc]

theorem seed_effect (s : CPU) :
    execute seedCode s = ((s.advance 6).put 22#5 (s.reg 19#5 + 72#64)).put 23#5 0#64 := by
  simp (config := {decide := true}) [execute, seedCode, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  simp [CPU.advance, CPU.put, BitVec.add_assoc, Crypto.RISCV64.reg_zero]

theorem domain_linked (s : CPU) (base : Addr) (pc : s.pc = base + 84#64) :
    domainPtr s = base + 7216#64 := by
  rw [domainPtr, pc]
  bv_omega

end Crypto.Kzg.CellChallenge.RISCV64

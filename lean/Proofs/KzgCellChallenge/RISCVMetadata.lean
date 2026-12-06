import Proofs.KzgCellChallenge.RISCVCopyReplay
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Instruction Addr Width CPU.advance CPU.put CPU.write)
open Crypto.Poly1305.RISCV64 (Op execute checkFragment decodeChunk)
open Crypto.HMACSHA256.ARM64 (writeWords)

abbrev scalar := liftInstruction

def arguments : List Op := [
  scalar ⟨.add 9 0 10, 2⟩, scalar ⟨.add 18 0 11, 2⟩, scalar ⟨.add 19 0 12, 2⟩,
  scalar ⟨.load .double 20 18 0, 4⟩, scalar ⟨.load .double 21 18 16, 4⟩]

def lengths : List Op := [
  scalar ⟨.addi 5 0 48, 4⟩, .mul false 6 20 5,
  scalar ⟨.addi 5 0 4096, 2⟩, scalar ⟨.addi 5 5 (-1984#64), 4⟩,
  .mul false 7 21 5, scalar ⟨.add 6 6 7, 2⟩, scalar ⟨.addi 6 6 48, 4⟩]

def stores : List Op := [
  scalar ⟨.store .double 6 19 16, 4⟩, scalar ⟨.addi 5 6 24, 4⟩, scalar ⟨.store .double 5 19 0, 4⟩,
  scalar ⟨.addi 5 0 24, 2⟩, scalar ⟨.store .double 5 19 8, 4⟩]

theorem metadata_decode (image : Image) :
    checkFragment image.chunks 28 arguments = true ∧ checkFragment image.chunks 42 lengths = true ∧
    checkFragment image.chunks 66 stores = true := by
  cases image <;> decide +kernel

theorem frame_decode (image : Image) :
    (image.chunks.take 14).mapM decodeChunk = some
      ((Crypto.HMACSHA256.RISCV64.enterCode .key).map fun i => Op.core (.core i)) := by
  cases image <;> decide +kernel

def cursorState (s : CPU) : CPU :=
  let regs := ((s.advance 14).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)
  (((regs.put 19#5 (s.reg 12#5)).put 20#5 (s.mem.read64 (s.reg 11#5))).put 21#5
    (s.mem.read64 (s.reg 11#5 + 16#64)))

def lengthWord (s : CPU) : Addr := s.reg 20#5 * 48#64 + s.reg 21#5 * 2112#64 + 48#64

def lengthState (s : CPU) : CPU :=
  (((s.advance 24).put 5#5 2112#64).put 7#5 (s.reg 21#5 * 2112#64)).put 6#5 (lengthWord s)

def storedState (s : CPU) : CPU :=
  let p := s.reg 19#5
  let m := ((s.mem.write64 (p + 16#64) (s.reg 6#5)).write64 p (s.reg 6#5 + 24#64)).write64
    (p + 8#64) 24#64
  ((s.advance 18).put 5#5 24#64).write m

set_option maxRecDepth 8192 in
theorem arguments_effect (s : CPU) : execute arguments s = cursorState s := by
  simp (config := {decide := true}) [execute, arguments, cursorState, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load,
    Crypto.RISCV64.reg_zero]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc, Vector.getElem_set]

set_option maxRecDepth 8192 in
theorem lengths_effect (s : CPU) : execute lengths s = lengthState s := by
  simp (config := {decide := true}) [execute, lengths, lengthState, lengthWord, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.reg_zero]
  simp only [CPU.advance, CPU.put, BitVec.add_assoc, Vector.set_set, Crypto.RISCV64.reg_zero,
    BitVec.zero_add]
  have prod (r k : Addr) : BitVec.ofNat 64 (r.toNat * k.toNat) = r * k := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
    simp
  have left := prod (s.reg 20#5) 48#64
  have right := prod (s.reg 21#5) 2112#64
  change BitVec.ofNat 64 ((s.reg 20#5).toNat * 48) = s.reg 20#5 * 48#64 at left
  change BitVec.ofNat 64 ((s.reg 21#5).toNat * 2112) = s.reg 21#5 * 2112#64 at right
  rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  simp only [BitVec.zero_add, show (0#64 : Addr).toNat = 0 from rfl, Nat.zero_add,
    show 48 % 18446744073709551616 = 48 by decide]
  rw [left, right]
  congr 1
  apply Vector.ext
  intro i hi
  by_cases five : i = 5 <;> by_cases six : i = 6 <;> by_cases seven : i = 7 <;>
    simp (config := {decide := true}) [Vector.getElem_set, eq_comm, five, six, seven]

set_option maxRecDepth 8192 in
theorem stores_effect (s : CPU) : execute stores s = storedState s := by
  simp (config := {decide := true}) [execute, stores, storedState, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.store,
    Crypto.RISCV64.reg_zero]
  simp [CPU.advance, CPU.put, CPU.write, BitVec.add_assoc, Vector.set_set]

end Crypto.Kzg.CellChallenge.RISCV64

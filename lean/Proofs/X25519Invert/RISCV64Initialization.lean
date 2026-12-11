import Proofs.X25519Invert.RISCV64Copy
import Proofs.X25519Invert.RISCV64Value

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Mul.Standard.RISCV64 (nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

def setAccumulator : List Op :=
  [scalar (.addi 5#5 0#5 1#64) 2, scalar (.store .double 5#5 2#5 32#64) 2,
   scalar (.store .double 0#5 2#5 40#64) 2, scalar (.store .double 0#5 2#5 48#64) 2,
   scalar (.store .double 0#5 2#5 56#64) 2, scalar (.addi 18#5 0#5 254#64) 4]

theorem finish_split : finish = copyPrefix 2#5 9#5 32 0 2 4 4 := by decide +kernel

set_option maxRecDepth 8192 in
theorem initialization_effect (s : CPU) :
    let out := execute initializeBody s
    out.mem = initializationWrites s ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 11#5 ∧
      out.reg 19#5 = s.reg 10#5 ∧ out.reg 18#5 = 254#64 ∧ out.pc = s.pc + 18#64 := by
  simp (config := {decide := true}) [initializeBody, initializationWrites, scalar, execute, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, CPU.write, CPU.advance, CPU.put, CPU.reg, nthWord, writeWords, BitVec.add_assoc]

theorem finish_effect (s : CPU)
    (apart : ∀ i < 4, ∀ j : Fin 8, 32 ≤
      ((s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val) - s.reg 9#5).toNat) :
    let out := execute finish s
    out.mem = writeWords s.mem (s.reg 9#5) (nthWord (accumulator s)) 4 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.pc + 24#64 ∧ out.reg 10#5 = s.reg 10#5 := by
  have copy := copy_prefix s 2#5 9#5 32 0 2 4 4 (by decide) (by decide) (by
    intro i hi j
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart i hi j)
  refine ⟨?_, ?_, (finish_control s).1, ?_⟩
  · rw [finish_split, copy.memory]
    simp [accumulator, memoryWords, nthWord, writeWords, BitVec.add_assoc]
  · rw [finish_split]
    exact copy.regs _ (by decide)
  · rw [finish_split]
    exact copy.regs _ (by decide)

end Crypto.X25519.Invert.RISCV64

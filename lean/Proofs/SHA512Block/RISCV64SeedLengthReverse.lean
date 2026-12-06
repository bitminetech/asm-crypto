import Proofs.SHA512Block.RISCV64SeedLengthBytes

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.SHA512SeedImage.RISCV64 (final)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside address_delta)

def lengthReverseSetup : List Op := [scalar (.addi 7 0 0) 2, scalar (.addi 28 18 112#64) 4]

def lengthReverseAddresses : List Op :=
  [scalar (.add 29 28 7) 4, scalar (.addi 30 0 7#64) 2,
    .core (.core (.sub 30 30 7)), scalar (.add 30 30 28) 2]

def lengthSwapBytes (offset : Addr) : List Op :=
  [scalar (.load .byte 5 29 offset) 4, scalar (.load .byte 6 30 offset) 4,
    scalar (.store .byte 6 29 offset) 4, scalar (.store .byte 5 30 offset) 4]

def lengthReverseLatch : List Op :=
  [scalar (.addi 7 7 1#64) 2, scalar (.addi 5 0 4#64) 2, scalar (.branch .ltu 7 5 (-48#64)) 4]

def lengthReverseCycle := lengthReverseAddresses ++ lengthSwapBytes 0#64 ++ lengthSwapBytes 8#64 ++ lengthReverseLatch

def lengthReverseSetupImage := (final.drop 55).take 2
def lengthReverseCycleImage := (final.drop 57).take 15

theorem lengthReverse_decodes :
    lengthReverseSetupImage.mapM decodeChunk = some lengthReverseSetup ∧
      lengthReverseCycleImage.mapM decodeChunk = some lengthReverseCycle := by decide +kernel

def swapOctets (m : Arm64.Memory) (lo hi : Addr) : Arm64.Memory :=
  (m.write8 lo (m.read8 hi)).write8 hi (m.read8 lo)

def reverseLengthPair (m : Arm64.Memory) (base index : Addr) : Arm64.Memory :=
  let a := base + index
  let b := 7#64 - index + base
  swapOctets (swapOctets m a b) (a + 8#64) (b + 8#64)

private theorem swapBytes_effect (s : CPU) (offset : Addr) :
    let out := execute (lengthSwapBytes offset) s
    out.mem = swapOctets s.mem (s.reg 29#5 + offset) (s.reg 30#5 + offset) ∧
      out.pc = s.pc + 16#64 ∧ out.reg 28#5 = s.reg 28#5 ∧ out.reg 7#5 = s.reg 7#5 ∧
      out.reg 29#5 = s.reg 29#5 ∧ out.reg 30#5 = s.reg 30#5 := by
  simp (config := {decide := true}) [lengthSwapBytes, swapOctets, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, CPU.advance, CPU.put, CPU.reg, CPU.write,
    BitVec.add_assoc]

theorem addresses_effect (s : CPU) :
    let out := execute lengthReverseAddresses s
    out.reg 29#5 = s.reg 28#5 + s.reg 7#5 ∧ out.reg 30#5 = 7#64 - s.reg 7#5 + s.reg 28#5 ∧
      out.mem = s.mem ∧ out.pc = s.pc + 12#64 ∧ out.reg 7#5 = s.reg 7#5 ∧ out.reg 28#5 = s.reg 28#5 := by
  simp (config := {decide := true}) [lengthReverseAddresses, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem lengthReverseBranch : ∀ i : Fin 4,
    Branch.taken .ltu (BitVec.ofNat 64 (i.val + 1)) 4#64 = decide (i.val + 1 < 4) := by decide +kernel

private theorem reverseLatch_effect (s : CPU) (i : Fin 4) (index : s.reg 7#5 = BitVec.ofNat 64 i.val) :
    let out := execute lengthReverseLatch s
    out.reg 7#5 = BitVec.ofNat 64 (i.val + 1) ∧ out.mem = s.mem ∧ out.reg 28#5 = s.reg 28#5 ∧
      out.pc = s.pc + (if i.val + 1 < 4 then -44#64 else 8#64) := by
  have raw : s.regs[7] = BitVec.ofNat 64 i.val := by simpa [CPU.reg] using index
  have inc : BitVec.ofNat 64 i.val + 1#64 = BitVec.ofNat 64 (i.val + 1) := by rw [BitVec.ofNat_add]
  by_cases more : i.val + 1 < 4 <;>
    simp (config := {decide := true}) [lengthReverseLatch, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.advance, CPU.put, CPU.reg, raw, inc, lengthReverseBranch i, more, BitVec.add_assoc]

structure LengthReverseView (s out : CPU) (i : Fin 4) : Prop where
  memory : out.mem = reverseLengthPair s.mem (s.reg 28#5) (BitVec.ofNat 64 i.val)
  index : out.reg 7#5 = BitVec.ofNat 64 (i.val + 1)
  pointer : out.reg 28#5 = s.reg 28#5
  pc : out.pc = s.pc + (if i.val + 1 < 4 then 0#64 else 52#64)

set_option maxRecDepth 8192 in
theorem lengthReverseCycle_effect (s : CPU) (i : Fin 4)
    (index : s.reg 7#5 = BitVec.ofNat 64 i.val) :
    LengthReverseView s (execute lengthReverseCycle s) i := by
  let first := execute lengthReverseAddresses s
  let high := execute (lengthSwapBytes 0#64) first
  let low := execute (lengthSwapBytes 8#64) high
  have pointer := addresses_effect s
  have swapHigh := swapBytes_effect first 0#64
  have swapLow := swapBytes_effect high 8#64
  have latch := reverseLatch_effect low i (swapLow.2.2.2.1.trans
    (swapHigh.2.2.2.1.trans (pointer.2.2.2.2.1.trans index)))
  unfold lengthReverseCycle
  simp only [execute_append]
  refine ⟨?_, latch.1, latch.2.2.1.trans (swapLow.2.2.1.trans
    (swapHigh.2.2.1.trans pointer.2.2.2.2.2)), ?_⟩
  · have lowMem : low.mem = _ := swapLow.1
    have highMem : high.mem = _ := swapHigh.1
    have lowLeft : high.reg 29#5 = _ := swapHigh.2.2.2.2.1.trans pointer.1
    have lowRight : high.reg 30#5 = _ := swapHigh.2.2.2.2.2.trans pointer.2.1
    rw [latch.2.1, lowMem, highMem, lowLeft, lowRight, show first.reg 29#5 = _ from pointer.1,
      show first.reg 30#5 = _ from pointer.2.1, show first.mem = _ from pointer.2.2.1, index]
    simp [reverseLengthPair]
  · have firstPC : first.pc = s.pc + 12#64 := pointer.2.2.2.1
    have highPC : high.pc = first.pc + 16#64 := swapHigh.2.1
    have lowPC : low.pc = high.pc + 16#64 := swapLow.2.1
    rw [latch.2.2.2, lowPC, highPC, firstPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    split <;> rfl

end Crypto.SHA512Block.RISCV64

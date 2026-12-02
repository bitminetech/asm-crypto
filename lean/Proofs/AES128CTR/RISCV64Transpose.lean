import Proofs.AES128CTR.RISCV64Code
import Proofs.AES128CTR.Transpose

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Keccak256 (byteLength decodeSequence)

def transposeRegister (i : Fin 8) : Reg := (#v[5#5, 6#5, 7#5, 28#5, 29#5, 30#5, 31#5, 17#5]).get i

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def bitSwapCode (word mask : Reg) (distance : Nat) : List Op :=
  let n := BitVec.ofNat 6 distance
  [scalar (.srli 9 word n) 4, scalar (.xor 9 9 word) 4, scalar (.and 9 9 mask) 2,
    scalar (.xor word word 9) 4, scalar (.slli 9 9 n) 2, scalar (.xor word word 9) 4]

def transposeWordCode (i : Fin 8) : List Op :=
  bitSwapCode (transposeRegister i) 12 7 ++ bitSwapCode (transposeRegister i) 13 14 ++
    bitSwapCode (transposeRegister i) 8 28

private def decoded :=
  decodeSequence decodeChunk Op.width (byteLength bitsliceInstructions) 0 bitsliceInstructions

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem transpose_word_bound (i : Fin 8) :
    let start := 0x16e + 60 * i.val
    (decoded.map fun entries => (entries.filter fun p => start ≤ p.1 && p.1 < start + 60).map Prod.snd) =
      some (transposeWordCode i) := by
  fin_cases i <;> decide +kernel

def runDecoded (code : List Op) (s : CPU) : CPU := code.foldl (fun cpu op => op.step cpu) s

theorem run_append (a b : List Op) (s : CPU) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  simp only [runDecoded, List.foldl_append]

set_option maxRecDepth 4096 in
theorem bit_swap_effect (s : CPU) (word mask : Reg) (distance : Nat)
    (wordReg : word ≠ 0#5) (wordScratch : word ≠ 9#5) (maskReg : mask ≠ 0#5)
    (maskScratch : mask ≠ 9#5) (short : distance < 64) :
    let out := runDecoded (bitSwapCode word mask distance) s
    out.reg word = swapWithin (s.reg word) (s.reg mask) distance ∧
      (∀ r, r ≠ 9#5 → r ≠ word → out.reg r = s.reg r) ∧ out.mem = s.mem ∧ out.pc = s.pc + 20#64 := by
  have scratchWord : (9#5 : Reg) ≠ word := wordScratch.symm
  constructor
  · simp (config := {decide := true}) [bitSwapCode, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, wordReg, wordScratch, scratchWord, maskReg, maskScratch, swapWithin, Nat.mod_eq_of_lt short]
    ac_rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro r temporary other
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp (config := {decide := true}) [bitSwapCode, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
          Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
          Crypto.RISCV64.Instruction.step, zero, temporary, other]
    · rfl
    · simp [bitSwapCode, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem transpose_word_effect (s : CPU) (i : Fin 8)
    (mask7 : s.reg 12#5 = 0x00AA00AA00AA00AA#64)
    (mask14 : s.reg 13#5 = 0x0000CCCC0000CCCC#64)
    (mask28 : s.reg 8#5 = 0x00000000F0F0F0F0#64) :
    let r := transposeRegister i
    let out := runDecoded (transposeWordCode i) s
    out.reg r = transposeBits (s.reg r) ∧
      (∀ other : Reg, other ≠ 9#5 → other ≠ r → out.reg other = s.reg other) ∧
      out.mem = s.mem ∧ out.pc = s.pc + 60#64 := by
  let r := transposeRegister i
  have distinct : ∀ j : Fin 8, transposeRegister j ≠ 0#5 ∧ transposeRegister j ≠ 9#5 ∧
      transposeRegister j ≠ 13#5 ∧ transposeRegister j ≠ 8#5 := by decide +kernel
  obtain ⟨general, scratch, maskB, maskC⟩ := distinct i
  let first := runDecoded (bitSwapCode r 12 7) s
  let second := runDecoded (bitSwapCode r 13 14) first
  let third := runDecoded (bitSwapCode r 8 28) second
  obtain ⟨valueA, regsA, memA, pcA⟩ :=
    bit_swap_effect s r 12 7 general scratch (by decide) (by decide) (by decide)
  obtain ⟨valueB, regsB, memB, pcB⟩ :=
    bit_swap_effect first r 13 14 general scratch (by decide) (by decide) (by decide)
  obtain ⟨valueC, regsC, memC, pcC⟩ :=
    bit_swap_effect second r 8 28 general scratch (by decide) (by decide) (by decide)
  have result : runDecoded (transposeWordCode i) s = third := by
    simp only [transposeWordCode, run_append]
    rfl
  dsimp only
  rw [result]
  refine ⟨?_, ?_, memC.trans (memB.trans memA), ?_⟩
  · change third.reg r = _
    change first.reg r = _ at valueA
    change second.reg r = _ at valueB
    have useB : first.reg 13 = s.reg 13#5 := regsA 13 (by decide) maskB.symm
    have useC : second.reg 8 = s.reg 8#5 := (regsB 8 (by decide) maskC.symm).trans (regsA 8 (by decide) maskC.symm)
    have useA : s.reg 12 = 0x00AA00AA00AA00AA#64 := mask7
    rw [valueC, valueB, valueA, useA, useB, useC, mask14, mask28]
    rfl
  · intro other temporary target
    exact (regsC other temporary target).trans ((regsB other temporary target).trans (regsA other temporary target))
  · change third.pc = _
    change first.pc = _ at pcA
    change second.pc = _ at pcB
    rw [pcC, pcB, pcA]
    simp [BitVec.add_assoc]

end Crypto.AES128CTR.RISCV64

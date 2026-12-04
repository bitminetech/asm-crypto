import Proofs.X25519Invert.RISCV64Regions

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Mul.RISCV64 (nthWord)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

def inputWords (s : CPU) := memoryWords s (s.reg 11#5)
def outputWords (s out : CPU) := memoryWords out (s.reg 10#5)

theorem memory_words_as_read (s : CPU) (p : Addr) : memoryWords s p = readWords s.mem p := rfl

theorem read_written (m : Arm64.Memory) (p : Addr) (w : Words) :
    readWords (writeWords m p (nthWord w) 4) p = w := by
  have shape : writeWords m p (nthWord w) 4 = storeWords m p w := by simp [writeWords, storeWords, nthWord]
  rw [shape]
  exact ARM64.read_store _ _ _

theorem saved_copy (s : CPU) (r : EntryRegions s) : initializationInput (execute save s) = inputWords s := by
  let reserved := execute save s
  obtain ⟨_, _, memory, regs⟩ := saved_effect s
  unfold initializationInput inputWords
  have src : reserved.reg 11#5 = s.reg 11#5 := regs _ (by decide)
  change memoryWords reserved (reserved.reg 11#5) = _
  rw [memory_words_as_read, memory_words_as_read, src, show reserved.mem = _ from memory, saved_base]
  apply ARM64.readWords_of_cells
  intro n inside
  apply writeWords_outside
  have slot : (regionSlice (fullStack s) 128 104).base = (fullStack s).base + 128#64 := rfl
  rw [← slot]
  apply stack_outside s r 128 104 (by decide)
  intro onStack
  exact r.inputSeparate _ ⟨onStack, caller_region_contains_offset _ r.inputValid n inside⟩

theorem head_value (s : CPU) (r : EntryRegions s) :
    savedInput (entryHead s) = inputWords s ∧ EthLib.Base.ByteOrder.ofLE (accumulator (entryHead s)).bytes = 1 := by
  let before := execute save s
  let head := entryHead s
  obtain ⟨mem, sp, _, _, _⟩ := initialization_effect before (input_separation s r)
  have memory : head.mem = initializationWrites before := mem
  have localSP : head.reg 2#5 = before.reg 2#5 := sp
  have numeric : EthLib.Base.ByteOrder.ofLE ((⟨1, 0, 0, 0⟩ : Words).bytes) = 1 := by decide +kernel
  refine ⟨?_, ?_⟩
  · change savedInput head = _
    unfold savedInput
    rw [memory_words_as_read, localSP, memory, initializationWrites, ← saved_copy s r]
    calc
      _ = readWords (writeWords before.mem (before.reg 2#5) (nthWord (initializationInput before)) 4) (before.reg 2#5) := by
        apply ARM64.readWords_of_cells
        intro j hj
        apply writeWords_outside
        rw [ARM64.translated_difference, BitVec.toNat_sub, BitVec.toNat_ofNat j 64, Nat.mod_eq_of_lt (by omega : j < 2^64)]
        change 32 ≤ (2^64 - 32 + j) % 2^64
        rw [Nat.mod_eq_of_lt (by omega : 2^64 - 32 + j < 2^64)]
        omega
      _ = _ := read_written _ _ _
  · change EthLib.Base.ByteOrder.ofLE (accumulator head).bytes = 1
    unfold accumulator
    rw [memory_words_as_read, localSP, memory, initializationWrites, read_written]
    exact numeric

end Crypto.X25519.Invert.RISCV64

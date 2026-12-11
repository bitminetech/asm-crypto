import Proofs.X25519Invert.RISCV64Regions

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Mul.Standard.RISCV64 (nthWord)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

def inputWords (s : CPU) := memoryWords s (s.reg 10#5)
def outputWords (s out : CPU) := memoryWords out (s.reg 11#5)

theorem memory_words_as_read (s : CPU) (p : Addr) : memoryWords s p = readWords s.mem p := rfl

theorem read_written (m : Arm64.Memory) (p : Addr) (w : Words) :
    readWords (writeWords m p (nthWord w) 4) p = w := by
  have shape : writeWords m p (nthWord w) 4 = storeWords m p w := by simp [writeWords, storeWords, nthWord]
  rw [shape]
  exact ARM64.read_store _ _ _

theorem saved_copy (s : CPU) (r : EntryRegions s) : inputWords (execute save s) = inputWords s := by
  let reserved := execute save s
  obtain ⟨_, _, memory, regs⟩ := saved_effect s
  unfold inputWords
  have src : reserved.reg 10#5 = s.reg 10#5 := regs _ (by decide)
  change memoryWords reserved (reserved.reg 10#5) = _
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
  obtain ⟨mem, sp, _, ptr, _, _⟩ := initialization_effect before
  have memory : head.mem = initializationWrites before := mem
  have localSP : head.reg 2#5 = before.reg 2#5 := sp
  have numeric : EthLib.Base.ByteOrder.ofLE ((⟨1, 0, 0, 0⟩ : Words).bytes) = 1 := by decide +kernel
  refine ⟨?_, ?_⟩
  · change savedInput head = _
    unfold savedInput
    rw [show head.reg 19#5 = before.reg 10#5 from ptr, memory_words_as_read, memory, initializationWrites, ← saved_copy s r]
    unfold inputWords
    rw [memory_words_as_read]
    apply ARM64.readWords_of_cells
    intro n hn
    apply writeWords_outside
    have savedSP : before.reg 2#5 = s.reg 2#5 - 176#64 := (saved_effect s).2.1
    have source : before.reg 10#5 = s.reg 10#5 := (saved_effect s).2.2.2 _ (by decide)
    rw [source, savedSP, ← local_base, BitVec.add_assoc]
    exact stack_outside s r 96 32 (by decide) _
      (fun p => r.inputSeparate _ ⟨p, caller_region_contains_offset _ r.inputValid _ hn⟩)
  · change EthLib.Base.ByteOrder.ofLE (accumulator head).bytes = 1
    unfold accumulator
    rw [memory_words_as_read, localSP, memory, initializationWrites, read_written]
    exact numeric

theorem entry_input_apart (s : CPU) (r : EntryRegions s) : InputApart (entryHead s) := by
  obtain ⟨_, sp₀, _, keep⟩ := saved_effect s
  obtain ⟨_, sp, _, ptr, _, _⟩ := initialization_effect (execute save s)
  have stack : (entryHead s).reg 2#5 = (fullStack s).base + 64#64 :=
    sp.trans (sp₀.trans (local_base s).symm)
  have src : (entryHead s).reg 19#5 = s.reg 10#5 := ptr.trans (keep _ (by decide))
  intro n hn
  rw [src, stack, OutsideBody, BitVec.add_sub_cancel, BitVec.add_assoc]
  have outside : ¬ (fullStack s).Contains (s.reg 10#5 + BitVec.ofNat 64 n) :=
    fun p => r.inputSeparate _ ⟨p, caller_region_contains_offset _ r.inputValid _ hn⟩
  have scratch := stack_outside s r 0 64 (by decide) _ outside
  rw [show (regionSlice (fullStack s) 0 64).base = (fullStack s).base by
    simp [regionSlice]] at scratch
  exact ⟨scratch,
    stack_outside s r 64 32 (by decide) _ outside, stack_outside s r 96 32 (by decide) _ outside⟩

end Crypto.X25519.Invert.RISCV64

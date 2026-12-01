import Proofs.Poly1305.RISCV64Blocks
import Proofs.Poly1305.MessageMemory
import Proofs.HMACSHA256.ARM64CopyLoop

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported

def tailCopyCode : Nat → List Op
  | 0 => []
  | n + 1 => tailCopyCode n ++ copyTailByte

structure TailPrefix (before out : CPU) (n : Nat) : Prop where
  index : out.reg 6#5 = BitVec.ofNat 64 n
  pc : out.pc = if n < remaining before then before.pc else before.pc + 22#64
  regs : ∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 → out.reg r = before.reg r
  bytes : ∀ i < n, out.mem.read8 (before.reg 2#5 + BitVec.ofNat 64 i) =
    before.mem.read8 (before.reg 11#5 + BitVec.ofNat 64 i)
  frame : ∀ p, n ≤ (p - before.reg 2#5).toNat → out.mem.cells p = before.mem.cells p
  canRead : ∀ p w, before.mem.canRead p w = true → out.mem.canRead p w = true
  canWrite : ∀ p w, out.mem.canWrite p w = before.mem.canWrite p w

set_option maxHeartbeats 4600000 in
theorem copy_tail_prefix (s : CPU) (n : Nat) (index : s.reg 6#5 = 0#64)
    (nonzero : 0 < remaining s) (short : remaining s < 16) (fits : n ≤ remaining s)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    TailPrefix s (execute (tailCopyCode n) s) n := by
  induction n with
  | zero =>
    refine ⟨index, by simp [tailCopyCode, execute, nonzero], fun _ _ _ _ => rfl,
      fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := execute (tailCopyCode n) s
    have before : TailPrefix s mid n := ih (by omega)
    have stack := before.regs 2#5 (by decide) (by decide) (by decide)
    have source := before.regs 11#5 (by decide) (by decide) (by decide)
    have count : remaining mid = remaining s := congrArg BitVec.toNat (before.regs 12#5 (by decide) (by decide) (by decide))
    let out := execute copyTailByte mid
    obtain ⟨memory, advanced, pc, regs⟩ := copy_tail_byte mid
    have counter : out.reg 6#5 = BitVec.ofNat 64 (n + 1) := by rw [advanced, before.index, BitVec.ofNat_add]
    have nextNat : (mid.reg 6#5 + 1#64).toNat = n + 1 := by
      rw [← advanced, counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have finish : out.pc = if n + 1 < remaining s then s.pc else s.pc + 22#64 := by
      rw [pc, nextNat, count, before.pc, if_pos (by omega : n < remaining s)]
    have written : out.mem = mid.mem.write8 (s.reg 2#5 + BitVec.ofNat 64 n)
        (mid.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 n)) := by
      rw [memory, stack, source, before.index]
    simp only [tailCopyCode, execute_append]
    refine ⟨counter, finish, fun r i j k => (regs r i j k).trans (before.regs r i j k), ?_, ?_, ?_, ?_⟩
    · intro i inside
      by_cases last : i = n
      · subst i
        rw [written, read8_write8, if_pos rfl]
        exact read8_of_cell _ (before.frame _ (by have h := apart n (by omega); omega))
      · rw [written, read8_write8, if_neg ?_]
        · exact before.bytes i (by omega)
        · intro same
          have offsets : BitVec.ofNat 64 i = BitVec.ofNat 64 n := by
            simpa only [BitVec.add_right_inj] using same
          have eq := congrArg BitVec.toNat offsets
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at eq
          exact last eq
    · intro p outside
      rw [written, cells_write8_outside]
      · exact before.frame p (by omega)
      · intro same
        rw [same, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at outside
        omega
    · intro p w read
      rw [written]
      exact canRead_write8 _ _ _ _ _ (before.canRead _ _ read)
    · intro p w
      rw [written, canWrite_write8, before.canWrite]

def prepareTailCode (n : Nat) : List Op := clearTail ++ tailCopyCode n ++ selectTail

structure TailData (before out : CPU) (n : Nat) : Prop where
  pc : out.pc = before.pc + 32#64
  source : out.reg 11#5 = before.reg 2#5
  count : out.reg 12#5 = 16#64
  regs : ∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 → r ≠ 11#5 → r ≠ 12#5 → out.reg r = before.reg r
  bytes : ∀ i < 16, out.mem.read8 (before.reg 2#5 + BitVec.ofNat 64 i) =
    if i < n then before.mem.read8 (before.reg 11#5 + BitVec.ofNat 64 i) else 0#8
  frame : ∀ p, 16 ≤ (p - before.reg 2#5).toNat → out.mem.cells p = before.mem.cells p
  canRead : ∀ p w, before.mem.canRead p w = true → out.mem.canRead p w = true
  canWrite : ∀ p w, out.mem.canWrite p w = before.mem.canWrite p w

private theorem padded_words (s : CPU) : paddedTail s =
    Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 2#5) (fun _ => 0#64) 2 := by
  simp only [paddedTail, Crypto.HMACSHA256.ARM64.writeWords, Nat.reduceMul, BitVec.add_zero]

private theorem padded_bytes (s : CPU) (i : Nat) (fits : i < 16) :
    (paddedTail s).read8 (s.reg 2#5 + BitVec.ofNat 64 i) = 0#8 := by
  let j : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have address : s.reg 2#5 + BitVec.ofNat 64 i =
      (s.reg 2#5 + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 j.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    dsimp [j]
    omega
  rw [padded_words, address, Crypto.HMACSHA256.ARM64.writeWords_byte _ _ _ 2 (i / 8) j (by omega) (by decide)]
  simp

set_option maxHeartbeats 5200000 in
theorem prepare_tail (s : CPU) (positive : 0 < remaining s) (short : remaining s < 16)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    TailData s (execute (prepareTailCode (remaining s)) s) (remaining s) := by
  let cleared := execute clearTail s
  let copied := execute (tailCopyCode (remaining s)) cleared
  let out := execute selectTail copied
  obtain ⟨atCopy, zeroed, index, preserve⟩ := clear_tail s
  have stack := preserve 2#5 (by decide)
  have start := preserve 11#5 (by decide)
  have count : remaining cleared = remaining s := congrArg BitVec.toNat (preserve 12#5 (by decide))
  have copiedTail : TailPrefix cleared copied (remaining s) :=
    copy_tail_prefix cleared (remaining s) index (by rwa [count]) (by rwa [count])
      (by rw [count]) (fun j inside => by rw [start, stack]; exact apart j (by rwa [← count]))
  have copiedPC : copied.pc = s.pc + 28#64 := by
    rw [copiedTail.pc, count, if_neg (Nat.lt_irrefl _), atCopy, BitVec.add_assoc]
    rfl
  have work := copiedTail.regs 2#5 (by decide) (by decide) (by decide)
  obtain ⟨mem, pc, src, len, regs⟩ := select_tail copied
  have finalPC : out.pc = s.pc + 32#64 := by rw [pc, copiedPC, BitVec.add_assoc]; rfl
  have effect : execute (prepareTailCode (remaining s)) s = out := by simp only [prepareTailCode, execute_append]; rfl
  rw [effect]
  refine ⟨finalPC, src.trans (work.trans stack), len,
    fun r i j k a b => (regs r a b).trans ((copiedTail.regs r i j k).trans (preserve r i)), ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [mem]
    have addr : s.reg 2#5 = cleared.reg 2#5 := stack.symm
    by_cases found : i < remaining s
    · rw [if_pos found, addr, copiedTail.bytes i found, start]
      apply read8_of_cell
      rw [zeroed, padded_words]
      exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 2 _ (apart i found)
    · rw [if_neg found, addr]
      have keep := copiedTail.frame (cleared.reg 2#5 + BitVec.ofNat 64 i) (by
        rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega)
      rw [read8_of_cell _ keep, stack, zeroed]
      exact padded_bytes s i hi
  · intro p outside
    rw [mem, copiedTail.frame p (by rw [stack]; omega), zeroed, padded_words]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 2 _ outside
  · intro p w read
    rw [mem]
    apply copiedTail.canRead
    rw [zeroed, padded_words]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 2 _ _ read
  · intro p w
    rw [mem, copiedTail.canWrite, zeroed, padded_words, Crypto.HMACSHA256.ARM64.writeWords_canWrite]

end Crypto.Poly1305.RISCV64

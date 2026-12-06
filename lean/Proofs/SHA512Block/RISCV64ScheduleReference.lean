import Proofs.SHA512Block.RISCV64ScheduleLoop
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr Memory)
open Crypto.Reference.SHA512Block (Block Word extendSchedule messageSchedule smallSigma0 smallSigma1)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open Crypto.ARM64.Imported (write64_cells_outside address_reconstruct)

def schedulePrefix (block : Block) (n : Nat) : Array Word :=
  (List.range n).foldl (fun words i => extendSchedule words (16+i)) block.toArray

theorem schedulePrefix_step (block : Block) (n : Nat) :
    schedulePrefix block (n + 1) = extendSchedule (schedulePrefix block n) (16 + n) := by
  rw [schedulePrefix, List.range_succ, List.foldl_append]
  rfl

theorem schedulePrefix_size (block : Block) (n : Nat) :
    (schedulePrefix block n).size = 16 + n := by
  induction n with
  | zero => simp [schedulePrefix]
  | succ n h => rw [schedulePrefix_step]; simp [extendSchedule, h, Nat.add_assoc]

def StoredSchedule (m : Memory) (base : Addr) (words : Array Word) : Prop :=
  ∀ i < words.size, m.read64 (base + wordOffset i) = words[i]!

private theorem read_written_word (m : Memory) (a v : Addr) : (m.write64 a v).read64 a = v := by
  simpa [writeWords] using writeWords_word m a (fun _ => v) 1 0 (by decide) (by decide)

private theorem earlier_word_unchanged (m : Memory) (base : Addr) (v : Word) (i n : Nat)
    (before : i < n) (small : 8 * (n + 1) < 2 ^ 64) :
    (m.write64 (base + wordOffset n) v).read64 (base + wordOffset i) =
      m.read64 (base + wordOffset i) := by
  apply read64_eq_of_cells
  intro k
  apply write64_cells_outside
  let address := base + wordOffset i + BitVec.ofNat 64 k.val
  let write := base + wordOffset n
  change 8 ≤ (address - write).toNat
  by_contra! close
  let delta := (address - write).toNat
  have same := address_reconstruct write address
  obtain ⟨k, hk⟩ := k
  change base + wordOffset n + BitVec.ofNat 64 delta =
    base + wordOffset i + BitVec.ofNat 64 k at same
  simp only [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add, BitVec.add_right_inj] at same
  have numbers := congrArg BitVec.toNat same
  have smallLeft : 8 * n + delta < 2 ^ 64 := by change delta < 8 at close; omega
  have smallRight : 8 * i + k < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallLeft, Nat.mod_eq_of_lt smallRight] at numbers
  omega

private theorem wordOffset_before (base : Addr) (i j : Nat) (fit : j ≤ i) :
    base + wordOffset i - wordOffset j = base + wordOffset (i - j) := by
  have decomposition : wordOffset i = wordOffset (i - j) + wordOffset j := by
    simp only [wordOffset, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.sub_add_cancel fit]
  rw [decomposition, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem scheduleValue_formula {m : Memory} {base : Addr} {words : Array Word} (n : Nat)
    (size : words.size = n) (fit : 16 ≤ n)
    (encoded : StoredSchedule m base words) :
    scheduleValue m (base + wordOffset n) =
      smallSigma1 words[n-2]! + words[n-7]! + smallSigma0 words[n-15]! + words[n-16]! := by
  have prev (j : Nat) (lo : 0 < j) (hi : j ≤ 16) :
      m.read64 (base + wordOffset n - wordOffset j) = words[n-j]! := by
    rw [wordOffset_before _ _ _ (by omega)]
    exact encoded _ (by omega)
  unfold scheduleValue
  rw [show 16#64 = wordOffset 2 from rfl, show 56#64 = wordOffset 7 from rfl,
    show 120#64 = wordOffset 15 from rfl, show 128#64 = wordOffset 16 from rfl]
  rw [prev 2 (by decide) (by decide), prev 7 (by decide) (by decide),
    prev 15 (by decide) (by decide), prev 16 (by decide) (by decide)]

private theorem storedSchedule_step {m : Memory} {base : Addr} {block : Block} (n : Nat)
    (small : n < 64) (encoded : StoredSchedule m base (schedulePrefix block n)) :
    let a := base + wordOffset (16 + n)
    StoredSchedule (m.write64 a (scheduleValue m a)) base (schedulePrefix block (n + 1)) := by
  let k := 16 + n
  let words := schedulePrefix block n
  let val := scheduleValue m (base + wordOffset k)
  have size : words.size = k := schedulePrefix_size block n
  have step : schedulePrefix block (n + 1) = words.push val := by
    rw [schedulePrefix_step]
    change words.push _ = words.push _
    congr 1
    exact (scheduleValue_formula k size (by dsimp [k]; omega) encoded).symm
  change StoredSchedule (m.write64 (base + wordOffset k) val) base (schedulePrefix block (n + 1))
  rw [step]
  intro i within
  have upper : i < k + 1 := by simpa [size] using within
  by_cases last : i = k
  · subst i
    rw [read_written_word, getElem!_pos (words.push val) k within]
    simpa [size] using (Array.getElem_push_eq (xs := words) (x := val)).symm
  · have before : i < k := by omega
    have inWords : i < words.size := by rwa [size]
    have old := encoded i inWords
    rw [earlier_word_unchanged _ _ _ _ _ before (by dsimp [k]; omega), old]
    change words[i]! = (words.push val)[i]!
    rw [getElem!_pos words i inWords, getElem!_pos (words.push val) i within,
      Array.getElem_push_lt inWords]

theorem extendMemorySchedule_reference (block : Block) (n count : Nat) (m : Memory) (base : Addr)
    (fit : n + count ≤ 64) (encoded : StoredSchedule m base (schedulePrefix block n)) :
    StoredSchedule (extendMemorySchedule count m (base + wordOffset (16 + n))) base
      (schedulePrefix block (n + count)) := by
  induction count generalizing n m with
  | zero => exact encoded
  | succ count ih =>
    have next := storedSchedule_step n (by omega) encoded
    have advance : base + wordOffset (16 + n) + 8#64 = base + wordOffset (16 + (n + 1)) := by
      change base + BitVec.ofNat 64 (8 * (16 + n)) + BitVec.ofNat 64 8 =
        base + BitVec.ofNat 64 (8 * (16 + (n + 1)))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply congrArg (base + ·)
      exact congrArg (BitVec.ofNat 64) (by omega)
    have result := ih (n + 1) _ (by omega) next
    simp only [extendMemorySchedule, advance]
    simpa only [Nat.add_succ, Nat.succ_add] using result

theorem extendSeedSchedule (block : Block) (m : Memory) (base : Addr)
    (initialized : StoredSchedule m base block.toArray) :
    StoredSchedule (extendMemorySchedule 64 m (base + 128#64)) base (messageSchedule block) :=
  extendMemorySchedule_reference block 0 64 m base (by decide) initialized

end Crypto.SHA512Block.RISCV64

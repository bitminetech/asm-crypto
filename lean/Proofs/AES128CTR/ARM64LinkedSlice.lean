import Proofs.AES128CTR.ARM64Linked

namespace Crypto.AES128CTR.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine routineImage decodeAt)

private def firstWord : List (BitVec 8) → Option (BitVec 32)
  | a :: b :: c :: d :: _ => some (d ++ c ++ b ++ a)
  | _ => none

private theorem firstWord_take (bytes : List (BitVec 8)) :
    firstWord (bytes.take 4) = firstWord bytes := by
  rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ <;> rfl

private theorem read_shift (full fragment : Arm64.Program) (start length off : Nat)
    (aligned : start % 4 = 0)
    (code : (full.code.drop start).take length = fragment.code) (within : off + 4 ≤ length) :
    full.readWordOff (start + off) = fragment.readWordOff off := by
  have remainder : (start + off) % 4 = off % 4 := by omega
  unfold Arm64.Program.readWordOff
  rw [remainder]
  split
  · rfl
  · change firstWord (full.code.drop (start + off)) = firstWord (fragment.code.drop off)
    have window := congrArg (fun bytes : List (BitVec 8) => (bytes.drop off).take 4) code
    simp only [List.drop_take, List.take_take, List.drop_drop,
      Nat.min_eq_left (by omega : 4 ≤ length - off)] at window
    rw [← firstWord_take, ← firstWord_take (fragment.code.drop off), window]

private theorem shift_straight_line {full fragment : BitVec 64 → Arm64.Program} {start off length : Nat}
    {ops : List Arm64.Instr} (aligned : start % 4 = 0)
    (code : (((full 0#64).code.drop start).take length) = (fragment 0#64).code)
    (within : off + 4 * ops.length ≤ length) (range : start + length < 2 ^ 64)
    (checked : checkStraightLine fragment off ops = true) :
    checkStraightLine full (start + off) ops = true := by
  induction ops generalizing off with
  | nil => rfl
  | cons op rest ih =>
    simp only [checkStraightLine, Bool.and_eq_true, decide_eq_true_eq] at checked ⊢
    have more : off + 4 ≤ length := by simp only [List.length_cons, Nat.mul_succ] at within; omega
    have decoded : decodeAt full (start + off) = decodeAt fragment off := by
      unfold decodeAt
      rw [read_shift _ _ _ _ _ aligned code more]
    have tail : off + 4 + 4 * rest.length ≤ length := by
      simp only [List.length_cons, Nat.mul_succ] at within
      omega
    refine ⟨⟨⟨⟨decoded.trans checked.1.1.1.1, by omega⟩, checked.1.1.2⟩, checked.1.2⟩, ?_⟩
    rw [Nat.add_assoc]
    exact ih tail checked.2

def routineSlice (bytes : List (Array UInt8)) (start count : Nat) : BitVec 64 → Arm64.Program :=
  routineImage ((bytes.drop (start / 4)).take count)

private def instructionBytes (chunk : Array UInt8) : List (BitVec 8) := chunk.toList.map UInt8.toBitVec

private theorem array_chunks (chunks : List (Array UInt8)) (acc : Array UInt8) :
    ((chunks.foldl (· ++ ·) acc).toList.map UInt8.toBitVec) =
      acc.toList.map UInt8.toBitVec ++ chunks.flatMap instructionBytes := by
  induction chunks generalizing acc with
  | nil => simp
  | cons chunk tail ih =>
    simp only [List.foldl_cons, ih, Array.toList_append, List.map_append, List.flatMap_cons,
      instructionBytes, List.append_assoc]

private theorem routine_code (chunks : List (Array UInt8)) (base : BitVec 64) :
    (routineImage chunks base).code = chunks.flatMap instructionBytes := by
  change (chunks.foldl (· ++ ·) #[]).toList.map UInt8.toBitVec = _
  simpa only [Array.toList_empty, List.map_nil, List.nil_append] using array_chunks chunks #[]

private theorem drop_left {α : Type} (a b : List α) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => rfl
  | cons i tail ih => exact ih

private theorem take_left {α : Type} (a b : List α) (n : Nat) :
    (a ++ b).take (a.length + n) = a ++ b.take n := by
  induction a with
  | nil => simp
  | cons i tail ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.take_succ_cons, ih]

private theorem drop_chunks (chunks : List (Array UInt8)) (n : Nat)
    (widths : ∀ a ∈ chunks, a.size = 4) :
    (chunks.flatMap instructionBytes).drop (n * 4) = (chunks.drop n).flatMap instructionBytes := by
  induction n generalizing chunks with
  | zero => rfl
  | succ n ih =>
    cases chunks with
    | nil => simp
    | cons first rest =>
      have size : (instructionBytes first).length = 4 := by simp [instructionBytes, widths first (by simp)]
      simp only [List.drop_succ_cons, List.flatMap_cons]
      rw [show (n + 1) * 4 = (instructionBytes first).length + n * 4 by omega,
        ← List.drop_drop, drop_left]
      exact ih rest (fun a member => widths a (List.mem_cons_of_mem _ member))

private theorem take_chunks (chunks : List (Array UInt8)) (n : Nat)
    (widths : ∀ a ∈ chunks, a.size = 4) :
    (chunks.flatMap instructionBytes).take (n * 4) = (chunks.take n).flatMap instructionBytes := by
  induction n generalizing chunks with
  | zero => rfl
  | succ n ih =>
    cases chunks with
    | nil => simp
    | cons first rest =>
      have size : (instructionBytes first).length = 4 := by simp [instructionBytes, widths first (by simp)]
      simp only [List.take_succ_cons, List.flatMap_cons]
      rw [show (n + 1) * 4 = (instructionBytes first).length + n * 4 by omega, take_left,
        ih rest (fun a member => widths a (List.mem_cons_of_mem _ member))]

theorem routine_slice_code (bytes : List (Array UInt8)) (start count : Nat)
    (aligned : start % 4 = 0) (widths : ∀ a ∈ bytes, a.size = 4) :
    ((routineImage bytes 0#64).code.drop start).take (4 * count) =
      (routineSlice bytes start count 0#64).code := by
  have drop : ((routineImage bytes 0#64).code.drop start) =
      (bytes.drop (start / 4)).flatMap instructionBytes := by
    rw [routine_code]
    simpa only [show start / 4 * 4 = start by omega] using drop_chunks bytes (start / 4) widths
  rw [drop, routineSlice, routine_code, Nat.mul_comm]
  exact take_chunks _ count (fun a member => widths a (List.mem_of_mem_drop member))

theorem checked_routine_slice {bytes : List (Array UInt8)} {start : Nat} {ops : List Arm64.Instr}
    (aligned : start % 4 = 0)
    (modeled : (((routineImage bytes 0#64).code.drop start).take (4 * ops.length)) =
      (routineSlice bytes start ops.length 0#64).code)
    (range : start + 4 * ops.length < 2 ^ 64)
    (checked : checkStraightLine (routineSlice bytes start ops.length) 0 ops = true) :
    checkStraightLine (routineImage bytes) start ops = true := by
  simpa only [Nat.add_zero] using shift_straight_line aligned modeled (by omega : 0 + 4 * ops.length ≤ 4 * ops.length)
    range checked

end Crypto.AES128CTR.ARM64

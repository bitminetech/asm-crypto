import Proofs.BlsFpToBytes.RISCVStandardEncoding
import Proofs.BlsFpMul.RISCVExit

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside bv_add_sub_add_left)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

def source (s : CPU) (i : Nat) : Addr := s.reg 2#5 + BitVec.ofNat 64 (8 * i)
def destination (i : Nat) : Nat := 8 * (5 - i)

def encoded (s : CPU) : CPU := execute encodeCode s

private theorem execute_cons (head : Op) (tail : List Op) (s : CPU) :
    execute (head :: tail) s = execute tail (head.step s) := rfl

private def loadState (s : CPU) (i : Nat) : CPU :=
  (s.advance 2).put 5#5 (s.mem.read64 (source s i))

private theorem load_step (s : CPU) (i : Nat) :
    (scalar (.load .double 5 2 (BitVec.ofNat 64 (8 * i))) 2).step s = loadState s i := rfl

private theorem load_keeps (s : CPU) (i : Nat) (r : Reg) (other : r ≠ 5#5) :
    (loadState s i).reg r = s.reg r := by
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
  · simp [loadState, Crypto.RISCV64.reg_put, zero, other]

private theorem load_value (s : CPU) (i : Nat) : (loadState s i).reg 5#5 = s.mem.read64 (source s i) := by
  simp [loadState, Crypto.RISCV64.reg_put]

private theorem load_pc (s : CPU) (i : Nat) : (loadState s i).pc = s.pc + 2#64 := rfl
private theorem load_memory (s : CPU) (i : Nat) : (loadState s i).mem = s.mem := rfl

attribute [local irreducible] execute loadState

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem limb_effect (s : CPU) (i : Nat) :
    let out := execute (encodeLimb i) s
    out.mem = s.mem.write64 (s.reg 9#5 + BitVec.ofNat 64 (destination i)) (Arm64.rev64 (s.mem.read64 (source s i))) ∧
    out.pc = s.pc + 66#64 ∧ ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → out.reg r = s.reg r := by
  rw [encodeLimb, execute_cons, load_step]
  dsimp only
  obtain ⟨mem, pc, registers⟩ := encode_word (loadState s i) (destination i)
  refine ⟨?_, ?_, fun r first second => (registers r second).trans (load_keeps s i r first)⟩
  · change (execute ((List.range 8).flatMap (encodeByte (destination i))) (loadState s i)).mem = _
    rw [mem, load_memory, load_keeps s i 9#5 (by decide), load_value]
  · change (execute ((List.range 8).flatMap (encodeByte (destination i))) (loadState s i)).pc = _
    rw [pc, load_pc, BitVec.add_assoc]
    rfl

structure EncodingInput (s : CPU) : Prop where
  srcValid : (Region.mk (s.reg 2#5) 48).Valid
  dstValid : (Region.mk (s.reg 9#5) 48).Valid
  apart : (Region.mk (s.reg 2#5) 48).Disjoint ⟨s.reg 9#5, 48⟩

private def storeLimb (s : CPU) (i : Nat) (m : Arm64.Memory) : Arm64.Memory :=
  m.write64 (s.reg 9#5 + BitVec.ofNat 64 (destination i)) (Arm64.rev64 (s.mem.read64 (source s i)))

private def stored (s : CPU) : Nat → Arm64.Memory
  | 0 => s.mem
  | n + 1 => storeLimb s n (stored s n)

private theorem stored_outside (s : CPU) (input : EncodingInput s) (n : Nat) (p : Addr)
    (other : ¬(Region.mk (s.reg 9#5) 48).Contains p) : (stored s n).cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have far : 48 ≤ (p - s.reg 9#5).toNat := caller_outside_delta _ input.dstValid p other
    have away : 8 ≤ (p - (s.reg 9#5 + BitVec.ofNat 64 (destination n))).toNat := by
      rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold destination; omega : destination n < 2 ^ 64)]
      have bound := (p - s.reg 9#5).isLt
      unfold destination
      omega
    exact (write64_cells_outside _ _ _ _ away).trans ih

private theorem retained (s : CPU) (input : EncodingInput s) (n i : Nat) (inside : i < 6) :
    (stored s n).read64 (source s i) = s.mem.read64 (source s i) := by
  apply read64_eq_of_cells
  intro j
  apply stored_outside s input n _
  intro written
  apply input.apart _ ⟨?_, written⟩
  rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ input.srcValid _ (by change 8 * i + j.val < 48; have := j.isLt; omega)

private def encodePrefix (count : Nat) : List Op := (List.range count).flatMap encodeLimb

private structure PrefixFacts (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = stored s n
  pc : out.pc = s.pc + BitVec.ofNat 64 (66 * n)
  regs : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → out.reg r = s.reg r

set_option maxRecDepth 12000 in
private theorem prefix_facts (s : CPU) (input : EncodingInput s) (n : Nat) (range : n ≤ 6) :
    PrefixFacts s (execute (encodePrefix n) s) n := by
  induction n with
  | zero =>
    have nil : execute [] s = s := by unfold execute; rfl
    simp only [encodePrefix, List.range_zero, List.flatMap_nil, nil]
    exact ⟨rfl, (BitVec.add_zero _).symm, fun _ _ _ => rfl⟩
  | succ n ih =>
    let old := execute (encodePrefix n) s
    have same : PrefixFacts s old n := ih (by omega)
    have split : execute (encodePrefix (n + 1)) s = execute (encodeLimb n) old := by
      simp only [encodePrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton, execute_append, old]
    rw [split]
    obtain ⟨mem, pc, regs⟩ := limb_effect old n
    refine ⟨?_, ?_, fun r first second => (regs r first second).trans (same.regs r first second)⟩
    · have src : source old n = source s n := by unfold source; rw [same.regs 2#5 (by decide) (by decide)]
      rw [mem, src, same.memory, same.regs 9#5 (by decide) (by decide), retained s input n n (by omega)]
      rfl
    · rw [pc, same.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

private theorem separate_word (m : Arm64.Memory) (base value : Addr) (read write : Nat)
    (fit : max read write + 8 < 2 ^ 64) (apart : read + 8 ≤ write ∨ write + 8 ≤ read) :
    (m.write64 (base + BitVec.ofNat 64 write) value).read64 (base + BitVec.ofNat 64 read) =
      m.read64 (base + BitVec.ofNat 64 read) := by
  apply read64_eq_of_cells
  intro j
  apply write64_cells_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have bound := j.isLt
  rw [Nat.mod_eq_of_lt (by omega : read + j.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega : write < 2 ^ 64)]
  omega

private theorem stored_at (s : CPU) (n i : Nat) (inside : i < n) (range : n ≤ 6) :
    (stored s n).read64 (s.reg 9#5 + BitVec.ofNat 64 (destination i)) =
      Arm64.rev64 (s.mem.read64 (source s i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stored, storeLimb]
    by_cases latest : i = n
    · subst i
      have hit := writeWords_word (stored s n) (s.reg 9#5 + BitVec.ofNat 64 (destination n))
        (fun _ => Arm64.rev64 (s.mem.read64 (source s n))) 1 0 (by decide) (by decide)
      simpa only [Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero, BitVec.add_zero] using hit
    · have fit : max (destination i) (destination n) + 8 < 2 ^ 64 := by unfold destination; omega
      have apart : destination i + 8 ≤ destination n ∨ destination n + 8 ≤ destination i := by
        unfold destination
        omega
      rw [separate_word _ _ _ _ _ fit apart]
      exact ih (by omega) (by omega)

structure EncodingFacts (s : CPU) : Prop where
  words : readLimbs (encoded s).mem (s.reg 9#5) = reverseWords (readLimbs s.mem (s.reg 2#5))
  pc : (encoded s).pc = s.pc + 396#64
  regs : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → (encoded s).reg r = s.reg r
  frame : ∀ p, ¬(Region.mk (s.reg 9#5) 48).Contains p → (encoded s).mem.cells p = s.mem.cells p

attribute [local irreducible] stored encoded

theorem encoding_facts (s : CPU) (input : EncodingInput s) : EncodingFacts s := by
  have path : PrefixFacts s (encoded s) 6 := by unfold encoded; exact prefix_facts s input 6 (by decide)
  refine ⟨?_, path.pc, path.regs, fun p outside => ?_⟩
  · rw [path.memory]
    simp only [readLimbs, reverseWords]
    have a := stored_at s 6 5 (by decide) (by decide)
    have b := stored_at s 6 4 (by decide) (by decide)
    have c := stored_at s 6 3 (by decide) (by decide)
    have d := stored_at s 6 2 (by decide) (by decide)
    have e := stored_at s 6 1 (by decide) (by decide)
    have f := stored_at s 6 0 (by decide) (by decide)
    simp only [destination, source, Nat.reduceSub, Nat.reduceMul, BitVec.add_zero] at a b c d e f
    rw [a, b, c, d, e, f]
  · rw [path.memory]
    exact stored_outside s input 6 p outside

end Crypto.BlsFpToBytes.RISCV64.StandardCall

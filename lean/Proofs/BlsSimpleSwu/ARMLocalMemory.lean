import Proofs.BlsSimpleSwu.ARMContext
import Proofs.BlsFpToBytes.ARMCall

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem local_valid {base : Address} (c : Invocation base) (offset bytes : Nat)
    (fits : offset + bytes ≤ 2432) : (regionSlice (frame c.cpu) offset bytes).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) fits

theorem local_inside {base : Address} (c : Invocation base) (offset bytes : Nat)
    (fits : offset + bytes ≤ 2432) {p : Address}
    (member : (regionSlice (frame c.cpu) offset bytes).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) fits p member

theorem local_disjoint {base : Address} (c : Invocation base) (a aLen b bLen : Nat)
    (ordered : a + aLen ≤ b) (fits : b + bLen ≤ 2432) :
    (regionSlice (frame c.cpu) a aLen).Disjoint (regionSlice (frame c.cpu) b bLen) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) ordered fits

theorem local_aligned {base : Address} (c : Invocation base) (off : Address)
    (low : off &&& 15#64 = 0#64) : (c.cpu.sp - off) &&& 15#64 = 0#64 :=
  Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) low

theorem working_aligned {base : Address} (c : Invocation base) :
    workingStack c.cpu &&& 15#64 = 0#64 :=
  local_aligned c 976#64 (by decide)

theorem work_aligned {base : Address} (c : Invocation base) : (workArea c.cpu).base.toNat % 8 = 0 := by
  rw [work_base]
  have bits := congrArg BitVec.toNat (working_aligned c)
  change (workingStack c.cpu).toNat &&& (2 ^ 4 - 1) = 0 at bits
  rw [Nat.and_two_pow_sub_one_eq_mod] at bits
  omega

theorem words_of_same_cells {m n : Arm64.Memory} (area : Region) (valid : area.Valid) (fits : 48 ≤ area.bytes)
    (same : ∀ p, area.Contains p → m.cells p = n.cells p) :
    readWords m area.base = readWords n area.base := by
  have word (offset : Nat) (size : offset + 8 ≤ 48) :
      m.read64 (area.base + BitVec.ofNat 64 offset) = n.read64 (area.base + BitVec.ofNat 64 offset) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (caller_region_contains_offset area valid _ (by have bound := i.isLt; omega))
  have first := word 0 (by decide)
  simp only [BitVec.add_zero] at first
  change (Crypto.BlsFpNeg.Words.mk (m.read64 area.base) (m.read64 (area.base + 8#64))
    (m.read64 (area.base + 16#64)) (m.read64 (area.base + 24#64))
    (m.read64 (area.base + 32#64)) (m.read64 (area.base + 40#64))) = _
  unfold readWords
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide),
    word 40 (by decide)]
  rfl

theorem word_of_same_cells {m n : Arm64.Memory} (area : Region) (valid : area.Valid) (off : Nat)
    (fits : off + 8 ≤ area.bytes) (same : ∀ p, area.Contains p → m.cells p = n.cells p) :
    m.read64 (area.base + BitVec.ofNat 64 off) = n.read64 (area.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset area valid _ (by have bound := i.isLt; omega))

theorem Context.literal_words {base : Address} {s : State}
    (c : Invocation base) (ctx : Context base c.cpu s) (kind : Literal)
    (fits : 48 ≤ (literalArea base kind).bytes) :
    readWords s.mem (literalArea base kind).base = readWords c.cpu.mem (literalArea base kind).base :=
  words_of_same_cells _ (c.validLiteral kind) fits (fun p held => ctx.keepsLiteral p ⟨kind, held⟩)

theorem Context.literal_word {base : Address} {s : State}
    (c : Invocation base) (ctx : Context base c.cpu s) (kind : Literal) (off : Nat)
    (fits : off + 8 ≤ (literalArea base kind).bytes) :
    s.mem.read64 ((literalArea base kind).base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 ((literalArea base kind).base + BitVec.ofNat 64 off) :=
  word_of_same_cells _ (c.validLiteral kind) off fits (fun p held => ctx.keepsLiteral p ⟨kind, held⟩)

#print axioms local_valid
#print axioms local_inside
#print axioms local_disjoint
#print axioms local_aligned
#print axioms working_aligned
#print axioms work_aligned
#print axioms words_of_same_cells
#print axioms word_of_same_cells
#print axioms Context.literal_words
#print axioms Context.literal_word

end Crypto.BlsSimpleSwu.ARM64

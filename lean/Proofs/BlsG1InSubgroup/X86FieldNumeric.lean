import Proofs.BlsG1InSubgroup.X86FieldChild

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

set_option maxRecDepth 18000

theorem read_word_of_frame {before after : Mem} {r : Region}
    (valid : r.Valid) (frame : ∀ p, r.Contains p → (byteView after).cells p = (byteView before).cells p)
    (i : Nat) (fits : i + 8 ≤ r.bytes) :
    after.readSize .q (r.base + BitVec.ofNat 64 i) =
      before.readSize .q (r.base + BitVec.ofNat 64 i) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  apply frame
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := j.isLt; omega)

theorem read_word_past_spill {before after : Mem} {r spill : Region}
    (valid : r.Valid) (apart : spill.Disjoint r)
    (frame : ∀ p, ¬spill.Contains p → (byteView after).cells p = (byteView before).cells p)
    (i : Nat) (fits : i + 8 ≤ r.bytes) :
    after.readSize .q (r.base + BitVec.ofNat 64 i) =
      before.readSize .q (r.base + BitVec.ofNat 64 i) :=
  read_word_of_frame valid (fun p h => frame p (fun hit => apart p ⟨hit,h⟩)) i fits

namespace StandardMul

open Crypto.BlsFpMul.X86_64.StandardCall

theorem save_frame {s : Cpu} {a : Authority} (atField : FieldPlacement a s)
    (p : Val) (outside : ¬(fieldSpill s).Contains p) :
    (byteView (afterSave s).mem).cells p = (byteView s.mem).cells p := by
  apply pushed_byte
  have delta := caller_outside_delta _ atField.spillValid _ outside
  change 64 ≤ (p - savedBase s).toNat at delta
  omega

theorem save_words {s : Cpu} {a : Authority} (atField : FieldPlacement a s)
    {r : Region} (valid : r.Valid) (apart : (fieldSpill s).Disjoint r) (full : 48 ≤ r.bytes) :
    wordsAt (afterSave s).mem r.base = wordsAt s.mem r.base := by
  have keep (i : Nat) (fits : i + 8 ≤ 48) :=
    read_word_past_spill valid apart (save_frame atField) i (by omega)
  have zero := keep 0 (by decide)
  change (afterSave s).mem.readSize .q (r.base + 0#64) = s.mem.readSize .q (r.base + 0#64) at zero
  simp only [BitVec.add_zero] at zero
  simp only [wordsAt, zero, keep 8 (by decide), keep 16 (by decide),
    keep 24 (by decide), keep 32 (by decide), keep 40 (by decide)]

end StandardMul

namespace ADXMul

open Crypto.BlsFpMul.X86_64.ADX

theorem save_frame {s : Cpu} {a : Authority} (atField : FieldPlacement a s)
    (p : Val) (outside : ¬(fieldSpill s).Contains p) :
    (byteView (afterSave s).mem).cells p = (byteView s.mem).cells p := by
  apply pushed_byte
  have delta := caller_outside_delta _ atField.spillValid _ outside
  change 64 ≤ (p - savedBase s).toNat at delta
  omega

theorem save_words {s : Cpu} {a : Authority} (atField : FieldPlacement a s)
    {r : Region} (valid : r.Valid) (apart : (fieldSpill s).Disjoint r) (full : 48 ≤ r.bytes) :
    wordsAt (afterSave s).mem r.base = wordsAt s.mem r.base := by
  have keep (i : Nat) (fits : i + 8 ≤ 48) :=
    read_word_past_spill valid apart (save_frame atField) i (by omega)
  have zero := keep 0 (by decide)
  change (afterSave s).mem.readSize .q (r.base + 0#64) = s.mem.readSize .q (r.base + 0#64) at zero
  simp only [BitVec.add_zero] at zero
  simp only [wordsAt, zero, keep 8 (by decide), keep 16 (by decide),
    keep 24 (by decide), keep 32 (by decide), keep 40 (by decide)]

end ADXMul

namespace StandardMul

open Crypto.BlsFpMul.X86_64.StandardCall

theorem inputs_of_entry {s : Cpu} {a : Authority} {base : Val}
    (placement : FieldPlacement a s) (live : s.ms = none) (pc : s.rip = base)
    (valid : (poolRegion base).Valid) (apart : (fieldSpill s).Disjoint (poolRegion base))
    (pool : modulusWords s base = Crypto.BlsFpNeg.modulusWords)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (right : Crypto.Kzg.FrMul.pack (wordsAt s.mem (s.regs.get .rsi)) < Crypto.BlsFpNeg.modulus) :
    Inputs s base := by
  have keep (i : Nat) (fits : i + 8 ≤ 56) :=
    read_word_past_spill valid apart (save_frame placement) i fits
  have zero := keep 0 (by decide)
  simp only [BitVec.add_zero] at zero
  refine ⟨live, pc, ?_, ?_, ?_⟩
  · have headEq : (poolRegion base).base = modulusAddress base := rfl
    rw [headEq] at zero
    simp only [modulusWords]
    rw [zero]
    have word (i : Nat) (fits : i + 8 ≤ 56) :
        (afterSave s).mem.readSize .q (modulusAddress base + BitVec.ofNat 64 i) =
          s.mem.readSize .q (modulusAddress base + BitVec.ofNat 64 i) := headEq ▸ keep i fits
    rw [word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide), word 40 (by decide)]
    exact pool
  · unfold constantWord at *
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inverse ⊢
    change (afterSave s).mem.readSize .q ((poolRegion base).base + 48#64) = _
    rw [keep 48 (by decide)]
    exact inverse
  · have kept := save_words placement placement.rightValid placement.rightApart (by decide : 48 ≤ 48)
    change wordsAt (afterSave s).mem (s.regs.get .rsi) = wordsAt s.mem (s.regs.get .rsi) at kept
    rw [kept]
    exact right

end StandardMul

namespace ADXMul

open Crypto.BlsFpMul.X86_64.ADX

theorem inputs_of_entry {s : Cpu} {a : Authority} {base : Val}
    (placement : FieldPlacement a s) (live : s.ms = none) (pc : s.rip = base)
    (valid : (poolRegion base).Valid) (apart : (fieldSpill s).Disjoint (poolRegion base))
    (pool : modulusWords s base = Crypto.BlsFpNeg.modulusWords)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (right : Crypto.Kzg.FrMul.pack (wordsAt s.mem (s.regs.get .rsi)) < Crypto.BlsFpNeg.modulus) :
    Inputs s base := by
  have keep (i : Nat) (fits : i + 8 ≤ 56) :=
    read_word_past_spill valid apart (save_frame placement) i fits
  have zero := keep 0 (by decide)
  simp only [BitVec.add_zero] at zero
  refine ⟨live, pc, ?_, ?_, ?_⟩
  · have headEq : (poolRegion base).base = modulusAddress base := rfl
    rw [headEq] at zero
    simp only [modulusWords]
    rw [zero]
    have word (i : Nat) (fits : i + 8 ≤ 56) :
        (afterSave s).mem.readSize .q (modulusAddress base + BitVec.ofNat 64 i) =
          s.mem.readSize .q (modulusAddress base + BitVec.ofNat 64 i) := headEq ▸ keep i fits
    rw [word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide), word 40 (by decide)]
    exact pool
  · unfold constantWord at *
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inverse ⊢
    change (afterSave s).mem.readSize .q ((poolRegion base).base + 48#64) = _
    rw [keep 48 (by decide)]
    exact inverse
  · have kept := save_words placement placement.rightValid placement.rightApart (by decide : 48 ≤ 48)
    change wordsAt (afterSave s).mem (s.regs.get .rsi) = wordsAt s.mem (s.regs.get .rsi) at kept
    rw [kept]
    exact right

end ADXMul

namespace Add

open Crypto.BlsFpAdd.X86_64.Standard
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)

theorem boundary_of_entry {s : Cpu} {a : Authority}
    (placement : FieldPlacement a s) (live : s.ms = none)
    (left : (memoryWords s (s.regs.get .rdi)).value < modulus)
    (right : (memoryWords s (s.regs.get .rsi)).value < modulus)
    (pool : memoryWords s (constantAddr (execute entryMoves s)) = modulusWords)
    (poolValid : (Region.mk (constantAddr (execute entryMoves s)) 48).Valid)
    (poolApart : (outField s).Disjoint ⟨constantAddr (execute entryMoves s),48⟩) :
    Boundary (execute entryMoves s) := by
  obtain ⟨dst, src₁, src₂, stack, memory, _, _⟩ := prefix_effect s live
  have view : ∀ p, memoryWords (execute entryMoves s) p = memoryWords s p := by
    intro p
    unfold memoryWords
    rw [memory]
  refine ⟨?_,?_,(view _).trans pool,?_,?_,?_⟩
  · rw [view,src₁]
    exact left
  · rw [view,src₂]
    exact right
  · intro i
    rw [dst]
    apply caller_outside_delta _ placement.outputValid
    intro hit
    exact poolApart _ ⟨hit,caller_region_contains_offset _ poolValid i.val i.isLt⟩
  · intro i
    rw [stack,dst]
    apply caller_outside_delta _ placement.outputValid
    intro hit
    have inside : (fieldSpill s).Contains (s.regs.get .rsp + BitVec.ofNat 64 i.val) := by
      let off : Nat := i.val
      have fits : 56 + off < (fieldSpill s).bytes := by change 56 + i.val < 64; have := i.isLt; omega
      have within := caller_region_contains_offset _ placement.spillValid (56 + off) fits
      change (fieldSpill s).Contains (s.regs.get .rsp - 56#64 + BitVec.ofNat 64 (56 + off)) at within
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at within
      have restore : s.regs.get .rsp - 56#64 + BitVec.ofNat 64 56 = s.regs.get .rsp := by bv_omega
      rwa [restore] at within
    exact placement.outputApart _ ⟨inside,hit⟩
  · rw [stack,memory]
    exact placement.link

end Add

end Crypto.BlsG1InSubgroup.X86_64

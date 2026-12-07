import Proofs.BlsPsi2.RISCVReturn
import Proofs.BlsPsi2.MemoryPlan

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2Add.ARM64 (original_words)

theorem low_high_apart {base : Addr} (c : Invocation base) :
    (lowZ c.cpu).Disjoint (highZ c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.point.extent (by change 192+48 ≤ 240; decide) (by change 240+48 ≤ 288; decide)

theorem low_high_in_temporary {base : Addr} (c : Invocation base) (p : Addr) :
    ((lowZ c.cpu).Contains p ∨ (highZ c.cpu).Contains p) → (temporary (pointArea c.cpu).base).Contains p := by
  have shapeLow : lowZ c.cpu = regionSlice (temporary (pointArea c.cpu).base) 0 48 := by
    change (⟨(pointArea c.cpu).base+192#64,48⟩ : Region) =
      ⟨(pointArea c.cpu).base+192#64+0#64,48⟩
    rw [BitVec.add_zero]
  have shapeHigh : highZ c.cpu = regionSlice (temporary (pointArea c.cpu).base) 48 48 := by
    change (⟨(pointArea c.cpu).base+240#64,48⟩ : Region) =
      ⟨(pointArea c.cpu).base+192#64+48#64,48⟩
    rw [BitVec.add_assoc]
    rfl
  have fit := coordinate_valid c.point.extent 2
  intro h
  rcases h with low | high
  · exact regionSlice_inside _ _ _ fit (by change 0+48 ≤ 96; decide) p (shapeLow ▸ low)
  · exact regionSlice_inside _ _ _ fit (by change 48+48 ≤ 96; decide) p (shapeHigh ▸ high)

theorem normalized_keeps {base : Addr} {c : Invocation base} {s t : CPU} (tail : NormalTail c s t)
    (p : Addr) (outside : ¬(temporary (pointArea c.cpu).base).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have low := caller_outside_delta _ (lowZ_valid c) p
    (fun h => outside (low_high_in_temporary c p (.inl h)))
  have high := caller_outside_delta _ (highZ_valid c) p
    (fun h => outside (low_high_in_temporary c p (.inr h)))
  rw [tail.finishMemory,writeWords_outside _ _ _ _ _ high,tail.firstMemory]
  exact writeWords_outside _ _ _ _ _ low

private def zeros : Words := ⟨0,0,0,0,0,0⟩

theorem normalized_value {base : Addr} {c : Invocation base} {s t : CPU}
    (before : Context c s) (tail : NormalTail c s t) :
    readCoordinate t.mem (temporary (pointArea c.cpu).base).base =
      if finite c.cpu then (montgomeryOne,0) else (0,0) := by
  have oneMem : ReadSame s.mem c.cpu.mem (oneArea base) :=
    fun p h => before.constant p (.inr (.inl h))
  have valueEq := oneMem.limbs c.oneInput.extent (by change 48 ≤ 48; decide)
  change readWords s.mem (oneArea base).base = readWords c.cpu.mem (oneArea base).base at valueEq
  have one : (readWords s.mem (oneArea base).base).value = montgomeryOne :=
    (congrArg Words.value valueEq).trans c.oneValue
  let want := if finite c.cpu then readWords s.mem (oneArea base).base else zeros
  have word (i : Fin 6) :
      s.mem.read64 ((oneArea base).base+BitVec.ofNat 64 (8 * i.val)) &&& finiteMask (finite c.cpu) =
        nthWord want i.val := by
    rw [read_words_at,mask_word]
    unfold want
    cases known : finite c.cpu
    · fin_cases i <;> rfl
    · rfl
  have lo : readWords (maskedOneCPU s).mem (lowZ c.cpu).base = want := by
    rw [tail.firstMemory]
    exact write_read_words _ _ _ _ word
  have same : readWords t.mem (lowZ c.cpu).base = want := by
    rw [tail.finishMemory]
    apply Eq.trans _ lo
    apply Crypto.BlsFp2Add.ARM64.words_from_read
    intro i
    rw [← read_words_at _ _ i]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    have bit : (lowZ c.cpu).Contains (((lowZ c.cpu).base+BitVec.ofNat 64 (8 * i.val))+BitVec.ofNat 64 j.val) := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      apply Crypto.ARM64.Imported.caller_region_contains_offset _ (lowZ_valid c)
      change 8 * i.val + j.val < 48
      have := i.isLt
      have := j.isLt
      omega
    exact writeWords_outside _ _ _ _ _
      (caller_outside_delta _ (highZ_valid c) _ (fun h => low_high_apart c _ ⟨bit,h⟩))
  have hi : readWords t.mem (highZ c.cpu).base = zeros := by
    rw [tail.finishMemory]
    exact write_read_words _ _ _ _ (fun i => by fin_cases i <;> rfl)
  have bh : (temporary (pointArea c.cpu).base).base+48#64 = (highZ c.cpu).base := by
    change (pointArea c.cpu).base+192#64+48#64 = (pointArea c.cpu).base+240#64
    rw [BitVec.add_assoc]
    rfl
  change ((readWords t.mem (lowZ c.cpu).base).value,
    (readWords t.mem ((temporary (pointArea c.cpu).base).base+48#64)).value) = _
  rw [same,bh,hi]
  unfold want
  cases b : finite c.cpu
  · rfl
  · simp only [if_true,one]
    rfl

end Crypto.BlsPsi2.RISCV64

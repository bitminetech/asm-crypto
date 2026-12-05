import Proofs.BlsFp2Mul.ARMCrossTerm
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (modulus)
open Crypto.ARM64.Imported (runDecoded caller_outside_delta caller_region_contains_offset)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def coefficient (m : Arm64.Memory) (base : Word) (i : Fin 2) :=
  readWords m (base + BitVec.ofNat 64 (48*i.val)) 6

def workRegion (s : Arm64.State) : Region := wordRegion s.sp 36

def preparesProducts : List Arm64.Instr := (firstTerm ++ secondTerm) ++ crossTerm

structure ProductBoundary (s : Arm64.State) : Prop where
  scratch : (workRegion s).Valid
  left : (wordRegion (s.readReg64 .x1) 12).Valid
  right : (wordRegion (s.readReg64 .x2) 12).Valid
  leftApart : (workRegion s).Disjoint (wordRegion (s.readReg64 .x1) 12)
  rightApart : (workRegion s).Disjoint (wordRegion (s.readReg64 .x2) 12)
  readLeft : ReadWords s.mem (s.readReg64 .x1) 12
  readRight : ReadWords s.mem (s.readReg64 .x2) 12
  readScratch : ReadWords s.mem s.sp 36
  writeScratch : WriteWords s.mem s.sp 36
  aligned : s.sp &&& 15#64 = 0#64

structure PreparedProducts (s t : Arm64.State) (a0 a1 b0 b1 : Nat) : Prop where
  first : pack (readWords t.mem t.sp 12) = a0*b0
  second : pack (readWords t.mem (t.sp + 96#64) 12) = a1*b1
  cross : pack (readWords t.mem (t.sp + 192#64) 12) = (a0+a1)*(b0+b1)
  frame : ∀ p, ¬(workRegion s).Contains p → t.mem.cells p = s.mem.cells p
  stack : t.sp = s.sp
  status : t.status = s.status
  destination : t.readReg64 .x0 = s.readReg64 .x0
  link : t.readReg64 .lr = s.readReg64 .lr
  readScratch : ReadWords t.mem t.sp 36

theorem sub_read {m : Arm64.Memory} {base : Word} {n offset count : Nat}
    (grant : ReadWords m base n) (within : offset + count ≤ n) :
    ReadWords m (base + BitVec.ofNat 64 (8*offset)) count := by
  intro i fits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  exact grant _ (by omega)

theorem sub_write {m : Arm64.Memory} {base : Word} {n offset count : Nat}
    (grant : WriteWords m base n) (within : offset + count ≤ n) :
    WriteWords m (base + BitVec.ofNat 64 (8*offset)) count := by
  intro i fits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  exact grant _ (by omega)

theorem word_slice_valid {base : Word} {n offset count : Nat}
    (whole : (wordRegion base n).Valid) (fits : offset + 8*count ≤ 8*n) (positive : 0 < count) :
    (wordRegion (base + BitVec.ofNat 64 offset) count).Valid :=
  slice_valid (wordRegion base n) offset (8*count) whole fits (by omega)

theorem write_work_outside (m : Arm64.Memory) (s : Arm64.State) (valid : (workRegion s).Valid)
    (offset count : Nat) (fits : offset + 8*count ≤ 288) (positive : 0 < count) (words : Nat → Word) :
    ∀ p, ¬(workRegion s).Contains p →
      (writeWords m (s.sp + BitVec.ofNat 64 offset) words count).cells p = m.cells p := by
  intro p outside
  have sliceOK : (slice (workRegion s) offset (8*count)).Valid :=
    slice_valid _ _ _ valid fits (by omega)
  apply writeWords_outside
  exact caller_outside_delta _ sliceOK _ (fun here =>
    outside (slice_inside _ _ _ valid fits (by omega) _ here))

theorem restore_input {s : Arm64.State} {m : Arm64.Memory} {base : Word}
    (valid : (wordRegion base 12).Valid) (apart : (workRegion s).Disjoint (wordRegion base 12))
    (frame : ∀ p, ¬(workRegion s).Contains p → m.cells p = s.mem.cells p) (i : Fin 2) :
    coefficient m base i = coefficient s.mem base i := by
  have h := i.isLt
  apply readWords_of_cells
  · exact slice_valid (wordRegion base 12) (48*i.val) 48 valid (by change 48*i.val+48 ≤ 96; omega) (by decide)
  · intro p hp
    exact frame _ (fun work => apart _ ⟨work, slice_inside (wordRegion base 12) (48*i.val) 48 valid
      (by change 48*i.val+48 ≤ 96; omega) (by decide) p hp⟩)

theorem keep_read (s : Arm64.State) (m : Arm64.Memory) (base : Word) (values : Nat → Word)
    (off count : Nat) (grant : ReadWords m base count) :
    ReadWords (writeWords m (s.sp + BitVec.ofNat 64 off) values 12) base count := by
  intro i hi
  exact writeWords_canRead _ _ _ _ _ _ (grant i hi)

theorem keep_write (s : Arm64.State) (m : Arm64.Memory) (base : Word) (values : Nat → Word)
    (off count : Nat) (grant : WriteWords m base count) :
    WriteWords (writeWords m (s.sp + BitVec.ofNat 64 off) values 12) base count := by
  intro i hi
  rw [writeWords_canWrite]
  exact grant i hi

end Crypto.BlsFp2Mul.ARM64

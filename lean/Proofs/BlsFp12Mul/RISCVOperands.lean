import Proofs.BlsFp12Mul.RISCVDispatch
import Proofs.BlsFp12Mul.Values
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp6Mul.ARMWordValue

namespace Crypto.BlsFp12Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read restricted_write)
open Crypto.BlsFpNeg (modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Context (initial curr : CPU) : Prop where
  grants : ∀ a : Access, a.permitted initial.mem = true → a.permitted curr.mem = true
  modulus : readWords curr.mem (constants initial).base = modulusWords
  inverse : curr.mem.read64 ((constants initial).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem operand_alias {base : Addr} (c : Invocation base) (i : Fin 4) (a : Operand) :
    workAt (layout c.cpu) i = a.address (layout c.cpu) ∨
      (fullRegion (workAt (layout c.cpu) i)).Disjoint (fullRegion (a.address (layout c.cpu))) := by
  cases a with
  | left j =>
    exact .inr (fun p both => (valid_layout c).workLeft p
      ⟨Crypto.BlsFp12Mul.work_inside (valid_layout c) i p both.1, coefficient_inside c.leftValid j p both.2⟩)
  | right j =>
    exact .inr (fun p both => (valid_layout c).workRight p
      ⟨Crypto.BlsFp12Mul.work_inside (valid_layout c) i p both.1, coefficient_inside c.rightValid j p both.2⟩)
  | scratch j =>
    by_cases h : i = j
    · exact .inl (congrArg (workAt (layout c.cpu)) h)
    · exact .inr (work_disjoint (valid_layout c) i j h)

theorem child_operand {base : Addr} (c : Invocation base) (a : Operand) :
    (layout c.cpu).child.Disjoint (fullRegion (a.address (layout c.cpu))) := by
  intro p ⟨inner, op⟩
  cases a with
  | left j => exact (valid_layout c).childLeft p ⟨inner, coefficient_inside c.leftValid j p op⟩
  | right j => exact (valid_layout c).childRight p ⟨inner, coefficient_inside c.rightValid j p op⟩
  | scratch j => exact (valid_layout c).childWork p ⟨inner, Crypto.BlsFp12Mul.work_inside (valid_layout c) j p op⟩

theorem shifted_read {r : Region} {m : Memory} (h : ReadWindow r m) (skip n : Nat)
    (aligned : skip % 8 = 0) (fits : skip + n ≤ r.bytes) :
    ReadWindow (slice r skip n) m := by
  intro off align extent
  change (Access.read (r.base + BitVec.ofNat 64 skip + BitVec.ofNat 64 off) .double).permitted m = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega) (by change off+8 ≤ n at extent; omega)

theorem shifted_write {r : Region} {m : Memory} (h : WriteWindow r m) (skip n : Nat)
    (aligned : skip % 8 = 0) (fits : skip + n ≤ r.bytes) :
    WriteWindow (slice r skip n) m := by
  intro off align extent
  change (Access.write (r.base + BitVec.ofNat 64 skip + BitVec.ofNat 64 off) .double).permitted m = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega) (by change off+8 ≤ n at extent; omega)

theorem operand_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (a : Operand) : ReadWindow (fullRegion (a.address (layout c.cpu))) s.mem := by
  have sizeLeft (i : Fin 2) : 288 * i.val + 288 ≤ (whole (layout c.cpu).left).bytes := by
    change _ ≤ 576; have := i.isLt; omega
  have sizeRight (i : Fin 2) : 288 * i.val + 288 ≤ (whole (layout c.cpu).right).bytes := sizeLeft i
  have sizeWork (i : Fin 4) : 1264 + 288 * i.val + 288 ≤ (stack c.cpu).bytes := by
    change _ ≤ 2528; have := i.isLt; omega
  have eq (i : Fin 4) : fullRegion (workAt (layout c.cpu) i) = slice (stack c.cpu) (1264 + 288 * i.val) 288 := by
    change slice (workArea (layout c.cpu)) (288 * i.val) 288 = _
    rw [work_slice]
    simp only [slice, BitVec.add_assoc, BitVec.ofNat_add]
  have init : ReadWindow (fullRegion (a.address (layout c.cpu))) c.cpu.mem := by
    cases a with
    | left i => exact shifted_read c.grantsLeft (288 * i.val) 288 (by omega) (sizeLeft i)
    | right i => exact shifted_read c.grantsRight (288 * i.val) 288 (by omega) (sizeRight i)
    | scratch i =>
      change ReadWindow (fullRegion (workAt (layout c.cpu) i)) c.cpu.mem
      rw [eq]
      exact shifted_read c.readStack _ 288 (by omega) (sizeWork i)
  exact fun o h e => ctx.grants _ (init o h e)

theorem operand_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (i : Fin 4) : WriteWindow (fullRegion (workAt (layout c.cpu) i)) s.mem := by
  have eq : fullRegion (workAt (layout c.cpu) i) = slice (stack c.cpu) (1264 + 288 * i.val) 288 := by
    change slice (workArea (layout c.cpu)) (288 * i.val) 288 = _
    rw [work_slice]
    simp only [slice, BitVec.add_assoc, BitVec.ofNat_add]
  rw [eq]
  have work := shifted_write c.writeStack (1264 + 288 * i.val) 288 (by omega)
    (by change _ ≤ 2528; have := i.isLt; omega)
  exact fun o h e => ctx.grants _ (work o h e)

theorem restrict_reads {scope : BorrowScope} {r : Region} {m : Memory}
    (valid : r.Valid) (read : ReadWindow r m) (held : ∀ p, r.Contains p → scope.protected p) :
    ReadWindow r (restrictMem scope m) := by
  intro off align fits
  have same := restricted_read (scope := scope) (m := m) (p := r.base + BitVec.ofNat 64 off) (n := 8)
    (fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact held _ (caller_region_contains_offset _ valid _ (by omega)))
  change ((_ % 8 == 0) && (restrictMem scope m).canRead (r.base + BitVec.ofNat 64 off) 8) = true
  rw [same]
  exact read off align fits

theorem restrict_writes {scope : BorrowScope} {r : Region} {m : Memory}
    (valid : r.Valid) (write : WriteWindow r m) (held : ∀ p, r.Contains p → scope.exclusive p) :
    WriteWindow r (restrictMem scope m) := by
  intro off align fits
  have same := restricted_write (scope := scope) (m := m) (p := r.base + BitVec.ofNat 64 off) (n := 8)
    (fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact held _ (caller_region_contains_offset _ valid _ (by omega)))
  change ((_ % 8 == 0) && (restrictMem scope m).canWrite (r.base + BitVec.ofNat 64 off) 8) = true
  rw [same]
  exact write off align fits

theorem operand_aligned {base : Addr} (c : Invocation base) (a : Operand) :
    (a.address (layout c.cpu)).toNat % 8 = 0 := by
  have alignedWork : (layout c.cpu).work.toNat % 8 = 0 := by
    change (c.cpu.reg 2 - 1264#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      ← Nat.mod_mod_of_dvd (c.cpu.reg 2).toNat (by decide : 8 ∣ 16)]
    rw [show (c.cpu.reg 2).toNat % 16 = 0 from c.alignedStack]
    decide
  have plus (p : Addr) (i : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 (288 * i)).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
    omega
  cases a
  · exact plus _ _ c.alignedLeft
  · exact plus _ _ c.alignedRight
  · exact plus _ _ alignedWork

open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def shortPool (s : CPU) := slice (constants s) 0 48

theorem short_pool_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (shortPool c.cpu).Contains p → (constants c.cpu).Contains p :=
  slice_inside _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide) p

theorem Context.after_path {base : Addr} (c : Invocation base) {s out : CPU} {events : List (List Access)}
    (ctx : Context c.cpu s) (path : Path c.cpu s events out)
    (cells : ∀ p, (constants c.cpu).Contains p → out.mem.cells p = s.mem.cells p) :
    Context c.cpu out := by
  refine ⟨fun a h => path.permission a (ctx.grants a h), ?_, ?_⟩
  · have fit : (shortPool c.cpu).Valid :=
      slice_valid _ 0 48 c.poolValid (by change 48 ≤ 56; decide) (by decide)
    have agreement : readWords out.mem (shortPool c.cpu).base = readWords s.mem (shortPool c.cpu).base :=
      words_agree out.mem s.mem fit (fun p hit => cells p (short_pool_inside c p hit))
    change readWords out.mem ((constants c.cpu).base + 0#64) =
      readWords s.mem ((constants c.cpu).base + 0#64) at agreement
    rw [BitVec.add_zero] at agreement
    exact agreement.trans ctx.modulus
  · have fits := slice_valid _ 48 8 c.poolValid (by change 48+8 ≤ 56; decide) (by decide)
    apply Eq.trans _ ctx.inverse
    apply read64_eq_of_cells
    intro j
    exact cells _ (slice_inside _ 48 8 c.poolValid (by change 48+8 ≤ 56; decide) (by decide) _
      (caller_region_contains_offset _ fits j.val j.isLt))

end Crypto.BlsFp12Mul.RISCV64

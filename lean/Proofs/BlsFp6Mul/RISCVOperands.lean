import Proofs.BlsFp6Mul.RISCVArguments
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp6Mul.ARMWordValue

namespace Crypto.BlsFp6Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp6Neg (fp2Region fullRegion)
open Crypto.BlsFpNeg (modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Context (initial curr : CPU) : Prop where
  grants : ∀ a : Access, a.permitted initial.mem = true → a.permitted curr.mem = true
  modulus : readWords curr.mem (constants initial).base = modulusWords
  inverse : curr.mem.read64 ((constants initial).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

structure Located (initial s : CPU) (site : Site) : Prop where
  pc : s.pc = (anchor initial site.operation.callee).pc
  output : s.reg 10#5 = workAddress (layout initial) site.output
  first : s.reg 11#5 = (Operation.firstArg site.operation).resolve (layout initial)
  second : ∀ b, Operation.secondArg site.operation = some b → s.reg 12#5 = b.resolve (layout initial)
  stack : s.reg 2#5 = (layout initial).work
  link : (s.reg 1#5).toNat % 2 = 0

theorem operand_alias {base : Addr} (c : Invocation base) (i : Fin 8) (a : Operand) :
    workAddress (layout c.cpu) i = a.resolve (layout c.cpu) ∨
      (fp2Region (workAddress (layout c.cpu) i)).Disjoint (fp2Region (a.resolve (layout c.cpu))) := by
  cases a with
  | left j =>
    exact .inr (fun p both => (valid_layout c).workLeft p
      ⟨operand_inside (valid_layout c) (.scratch i) p both.1, operand_inside (valid_layout c) (.left j) p both.2⟩)
  | right j =>
    exact .inr (fun p both => (valid_layout c).workRight p
      ⟨operand_inside (valid_layout c) (.scratch i) p both.1, operand_inside (valid_layout c) (.right j) p both.2⟩)
  | scratch j =>
    by_cases h : i = j
    · exact .inl (congrArg (workAddress (layout c.cpu)) h)
    · exact .inr (work_disjoint (valid_layout c) i j h)

theorem child_operand {base : Addr} (c : Invocation base) (a : Operand) :
    (layout c.cpu).child.Disjoint (fp2Region (a.resolve (layout c.cpu))) := by
  intro p ⟨inner, op⟩
  have parent := operand_inside (valid_layout c) a p op
  cases a
  · exact (valid_layout c).childLeft p ⟨inner, parent⟩
  · exact (valid_layout c).childRight p ⟨inner, parent⟩
  · exact (valid_layout c).childWork p ⟨inner, parent⟩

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
    (a : Operand) : ReadWindow (fp2Region (a.resolve (layout c.cpu))) s.mem := by
  have sizeLeft (i : Fin 3) : 96 * i.val + 96 ≤ (fullRegion (layout c.cpu).left).bytes := by
    change _ ≤ 288; have := i.isLt; omega
  have sizeRight (i : Fin 3) : 96 * i.val + 96 ≤ (fullRegion (layout c.cpu).right).bytes := sizeLeft i
  have sizeWork (i : Fin 8) : 384 + 96 * i.val + 96 ≤ (stack c.cpu).bytes := by
    change _ ≤ 1264; have := i.isLt; omega
  have eq (i : Fin 8) : fp2Region (workAddress (layout c.cpu) i) = slice (stack c.cpu) (384 + 96 * i.val) 96 := by
    change slice (workRegion (layout c.cpu)) (96 * i.val) 96 = _
    rw [work_slice]
    simp only [slice, BitVec.add_assoc, BitVec.ofNat_add]
  have init : ReadWindow (fp2Region (a.resolve (layout c.cpu))) c.cpu.mem := by
    cases a with
    | left i => exact shifted_read c.grantsLeft (96 * i.val) 96 (by omega) (sizeLeft i)
    | right i => exact shifted_read c.grantsRight (96 * i.val) 96 (by omega) (sizeRight i)
    | scratch i =>
      change ReadWindow (fp2Region (workAddress (layout c.cpu) i)) c.cpu.mem
      rw [eq]
      exact shifted_read c.readStack _ 96 (by omega) (sizeWork i)
  exact fun o h e => ctx.grants _ (init o h e)

theorem operand_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (i : Fin 8) : WriteWindow (fp2Region (workAddress (layout c.cpu) i)) s.mem := by
  have eq : fp2Region (workAddress (layout c.cpu) i) = slice (stack c.cpu) (384 + 96 * i.val) 96 := by
    change slice (workRegion (layout c.cpu)) (96 * i.val) 96 = _
    rw [work_slice]
    simp only [slice, BitVec.add_assoc, BitVec.ofNat_add]
  rw [eq]
  have work := shifted_write c.writeStack (384 + 96 * i.val) 96 (by omega)
    (by change _ ≤ 1264; have := i.isLt; omega)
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
    (a.resolve (layout c.cpu)).toNat % 8 = 0 := by
  have alignedWork : (layout c.cpu).work.toNat % 8 = 0 := by
    change (c.cpu.reg 2 - 880#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      ← Nat.mod_mod_of_dvd (c.cpu.reg 2).toNat (by decide : 8 ∣ 16)]
    rw [show (c.cpu.reg 2).toNat % 16 = 0 from c.alignedStack]
    decide
  have plus (p : Addr) (i : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 (96 * i)).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
    omega
  cases a
  · exact plus _ _ c.alignedLeft
  · exact plus _ _ c.alignedRight
  · exact plus _ _ alignedWork

end Crypto.BlsFp6Mul.RISCV64

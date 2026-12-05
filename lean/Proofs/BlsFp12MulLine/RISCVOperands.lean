import Proofs.BlsFp12MulLine.RISCVDispatch
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFp12MulLine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp6Neg (fp2Region fullRegion)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read restricted_write)

structure Context (initial curr : CPU) : Prop where
  grants : ∀ a : Access, a.permitted initial.mem = true → a.permitted curr.mem = true
  modulus : readWords curr.mem (constants initial).base = modulusWords
  inverse : curr.mem.read64 ((constants initial).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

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


theorem operand_alias {base : Addr} (c : Invocation base) (d : Destination) (a : Operand) :
    d.address (layout c.cpu) = a.address (layout c.cpu) ∨
      (fp2Region (d.address (layout c.cpu))).Disjoint (fp2Region (a.address (layout c.cpu))) := by
  by_cases same : Operand.writable d = a
  · exact .inl (congrArg (Operand.address (layout c.cpu)) same)
  · exact .inr (Operand.disjoint (valid_layout c) _ _ same)

theorem child_operand {base : Addr} (c : Invocation base) (a : Operand) :
    (layout c.cpu).child.Disjoint (fp2Region (a.address (layout c.cpu))) :=
  a.child_apart (valid_layout c)

theorem scratch_window (s : CPU) (i : Fin 14) :
    fp2Region ((Operand.writable (.scratch i)).address (layout s)) =
      slice (stack s) (384 + 96 * i.val) 96 := by
  change slice (layout s).workRegion (96 * i.val) 96 = _
  rw [work_slice]
  simp only [slice, BitVec.add_assoc, BitVec.ofNat_add]

theorem scratch_window_fits (s : CPU) (i : Fin 14) :
    384 + 96 * i.val + 96 ≤ (stack s).bytes := by
  change _ ≤ 1840
  have := i.isLt
  omega

theorem operand_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (a : Operand) : ReadWindow (fp2Region (a.address (layout c.cpu))) s.mem := by
  have init : ReadWindow (fp2Region (a.address (layout c.cpu))) c.cpu.mem := by
    cases a with
    | line i =>
      exact shifted_read c.grantsLine (96 * i.val) 96 (by omega)
        ((Operand.line i).offset_fits (layout c.cpu))
    | writable d =>
      cases d with
      | accumulator i =>
        exact shifted_read c.readState (96 * i.val) 96 (by omega)
          ((Operand.writable (.accumulator i)).offset_fits (layout c.cpu))
      | scratch i =>
        rw [scratch_window]
        exact shifted_read c.readStack _ 96 (by omega) (scratch_window_fits c.cpu i)
  exact fun o h e => ctx.grants _ (init o h e)

theorem operand_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (d : Destination) : WriteWindow (fp2Region (d.address (layout c.cpu))) s.mem := by
  have init : WriteWindow (fp2Region (d.address (layout c.cpu))) c.cpu.mem := by
    cases d with
    | accumulator i =>
      exact shifted_write c.writeState (96 * i.val) 96 (by omega)
        ((Operand.writable (.accumulator i)).offset_fits (layout c.cpu))
    | scratch i =>
      change WriteWindow (fp2Region ((Operand.writable (.scratch i)).address (layout c.cpu))) c.cpu.mem
      rw [scratch_window]
      exact shifted_write c.writeStack _ 96 (by omega) (scratch_window_fits c.cpu i)
  exact fun o h e => ctx.grants _ (init o h e)

theorem output_held {base : Addr} (c : Invocation base) (d : Destination) (p : Addr) :
    (fp2Region (d.address (layout c.cpu))).Contains p →
      (stack c.cpu).Contains p ∨ (layout c.cpu).stateRegion.Contains p := by
  intro hit
  have held := (Operand.writable d).inside (valid_layout c) p hit
  cases d with
  | accumulator i => exact .inr held
  | scratch i => exact .inl (work_inside c p held)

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
  have alignedWork : (layout c.cpu).scratch.toNat % 8 = 0 := by
    change (c.cpu.reg 2 - 1456#64).toNat % 8 = 0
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
  cases a with
  | line i => exact plus _ _ c.alignedLine
  | writable d =>
    cases d with
    | accumulator i => exact plus _ _ c.alignedState
    | scratch i => exact plus _ _ alignedWork

end Crypto.BlsFp12MulLine.RISCV64

import Proofs.BlsFp12CyclotomicSquare.RISCVDispatch
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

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
  rw [d.fp2Region_address, a.fp2Region_address]
  exact d.same_or_apart (valid_layout c) a

theorem child_operand {base : Addr} (c : Invocation base) (a : Operand) :
    (layout c.cpu).child.Disjoint (fp2Region (a.address (layout c.cpu))) :=
  a.apart_child (valid_layout c)

theorem child_destination {base : Addr} (c : Invocation base) (a : Destination) :
    (layout c.cpu).child.Disjoint (fp2Region (a.address (layout c.cpu))) :=
  a.apart_child (valid_layout c)

theorem scratch_window (s : CPU) (i : Fin 8) :
    (Operand.scratch i).region (layout s) = slice (stack s) (384 + 96 * i.val) 96 := by
  change slice (layout s).workRegion (96 * i.val) 96 = _
  rw [work_slice]
  simp only [slice, BitVec.add_assoc, BitVec.ofNat_add]

theorem scratch_window_fits (s : CPU) (i : Fin 8) :
    384 + 96 * i.val + 96 ≤ (stack s).bytes := by
  change _ ≤ 1264
  have := i.isLt
  omega

theorem operand_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (a : Operand) : ReadWindow (fp2Region (a.address (layout c.cpu))) s.mem := by
  rw [a.fp2Region_address]
  have init : ReadWindow (a.region (layout c.cpu)) c.cpu.mem := by
    cases a with
    | input i =>
      exact shifted_read c.readInput (96 * i.val) 96 (by omega)
        ((Operand.input i).offset_fits (layout c.cpu))
    | scratch i =>
      rw [scratch_window]
      exact shifted_read c.readStack _ 96 (by omega) (scratch_window_fits c.cpu i)
  exact fun o h e => ctx.grants _ (init o h e)

theorem destination_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (d : Destination) : ReadWindow (fp2Region (d.address (layout c.cpu))) s.mem := by
  cases d with
  | output i =>
    have initial := shifted_read c.readResult (96 * i.val) 96 (by omega)
      ((Destination.output i).offset_fits (layout c.cpu))
    exact fun o h e => ctx.grants _ (initial o h e)
  | scratch i =>
    exact operand_read c ctx (.scratch i)

theorem operand_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (d : Destination) : WriteWindow (fp2Region (d.address (layout c.cpu))) s.mem := by
  rw [d.fp2Region_address]
  have init : WriteWindow (d.region (layout c.cpu)) c.cpu.mem := by
    cases d with
    | output i =>
      exact shifted_write c.writeResult (96 * i.val) 96 (by omega)
        ((Destination.output i).offset_fits (layout c.cpu))
    | scratch i =>
      change WriteWindow ((Operand.scratch i).region (layout c.cpu)) c.cpu.mem
      rw [scratch_window]
      exact shifted_write c.writeStack _ 96 (by omega) (scratch_window_fits c.cpu i)
  exact fun o h e => ctx.grants _ (init o h e)

theorem output_held {base : Addr} (c : Invocation base) (d : Destination) (p : Addr) :
    (fp2Region (d.address (layout c.cpu))).Contains p →
      (stack c.cpu).Contains p ∨ (layout c.cpu).resultRegion.Contains p := by
  rw [d.fp2Region_address]
  intro hit
  have held := d.inside (valid_layout c) p hit
  cases d
  · exact .inr held
  · exact .inl (work_inside c p held)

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

private theorem alignedWork {base : Addr} (c : Invocation base) :
    (layout c.cpu).work.toNat % 8 = 0 := by
  change (c.cpu.reg 2 - 880#64).toNat % 8 = 0
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
    ← Nat.mod_mod_of_dvd (c.cpu.reg 2).toNat (by decide : 8 ∣ 16)]
  rw [show (c.cpu.reg 2).toNat % 16 = 0 from c.alignedStack]
  decide

private theorem address_align (p : Addr) (i : Nat) (aligned : p.toNat % 8 = 0) :
    (p + BitVec.ofNat 64 (96 * i)).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
  omega

theorem operand_aligned {base : Addr} (c : Invocation base) (a : Operand) :
    (a.address (layout c.cpu)).toNat % 8 = 0 := by
  cases a
  · exact address_align _ _ c.inputAligned
  · exact address_align _ _ (alignedWork c)

theorem destination_aligned {base : Addr} (c : Invocation base) (a : Destination) :
    (a.address (layout c.cpu)).toNat % 8 = 0 := by
  cases a
  · exact address_align _ _ c.resultAligned
  · exact address_align _ _ (alignedWork c)

end Crypto.BlsFp12CyclotomicSquare.RISCV64

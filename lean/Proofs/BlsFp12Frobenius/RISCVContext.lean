import Proofs.BlsFp12Frobenius.RISCVRestore
import Proofs.BlsFp6Mul.RISCVOperands

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.RISCV64 (Addr CPU Access Memory)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell caller_region_contains_offset
  caller_region_read caller_region_write)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp6Neg (fp2Region readFp2 fp2_bytes_agree)
open Crypto.BlsFp12Mul (whole)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside words_agree)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)

theorem Op.keeps_read (op : Op) (s : CPU) (p : Addr) (n : Nat) (previous : s.mem.canRead p n = true) :
    (op.step s).mem.canRead p n = true := by
  cases op with
  | ordinary op => exact op.keeps_read s p n previous
  | unsignedHalfword _ _ _ => exact previous

private theorem ordinary_read {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t)
    (p : Addr) (n : Nat) (ready : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact ready
  | @step s t op events _ _ _ ih => exact ih (op.keeps_read s p n ready)

private theorem negate_read {base : Addr} {s t : CPU} {code : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)} (run : Crypto.Poly1305.RISCV64.Replay BlsFpNeg.riscvInstructions base s code events t)
    (p : Addr) (n : Nat) (ready : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact ready
  | @step s t op code events _ _ _ ih => exact ih ((op.memory_grants s p n).2 ready)

private theorem multiply_read {start s t : CPU} {events : List (List Access)}
    (run : BlsFp2Mul.RISCV64.Path start s events t)
    (p : Addr) (n : Nat) (ready : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact ready
  | segment _ front _ ih => exact ih (ordinary_read front p n ready)

private theorem replay_read {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events : List (List Observation)}
    (run : Replay bytes base s events t) (p : Addr) (n : Nat) (ready : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact ready
  | @step s t op events _ _ _ ih => exact ih (op.keeps_read s p n ready)

theorem Path.keeps_read {base : Addr} {s t : CPU} {events : List (List Observation)}
    (run : Path base s events t) (p : Addr) (n : Nat) (ready : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact ready
  | localStep front _ ih => exact ih (replay_read front p n ready)
  | negate front _ ih => exact ih (negate_read front p n ready)
  | multiply _ front _ ih => exact ih (multiply_read front p n ready)

private theorem ordinary_perm {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t op events _ _ _ ih => exact ih.trans (op.permissions s p)

private theorem negate_perm {base : Addr} {s t : CPU} {code : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)} (run : Crypto.Poly1305.RISCV64.Replay BlsFpNeg.riscvInstructions base s code events t)
    (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t op code events _ _ _ ih => exact ih.trans (op.permissions s p)

private theorem multiply_perm {start s t : CPU} {events : List (List Access)}
    (run : BlsFp2Mul.RISCV64.Path start s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ front _ ih => exact ih.trans (ordinary_perm front p)

private theorem replay_perm {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events : List (List Observation)}
    (run : Replay bytes base s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t op events _ _ _ ih => exact ih.trans (op.permissions s p)

theorem Path.permissions {base : Addr} {s t : CPU} {events : List (List Observation)}
    (run : Path base s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | localStep front _ ih => exact ih.trans (replay_perm front p)
  | negate front _ ih => exact ih.trans (negate_perm front p)
  | multiply _ front _ ih => exact ih.trans (multiply_perm front p)

theorem Path.keeps_write {base : Addr} {s t : CPU} {events : List (List Observation)}
    (run : Path base s events t) (p : Addr) (n : Nat) (ready : s.mem.canWrite p n = true) :
    t.mem.canWrite p n = true :=
  (allPerm_eq_of_perm run.permissions (fun p => p.w && !p.x) p n).trans ready

theorem Path.images {base : Addr} (c : Invocation base) {t : CPU} {events : List (List Observation)}
    (run : Path base c.cpu events t) : Images base t.mem := by
  refine ⟨?_, ?_⟩
  · intro image i hi
    have belongs : (image.region base).Contains (image.base base + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ (c.codeValid image) _ (by
        change i < byteLength image.bytes + 2
        omega)
    have apart : ¬ (parameters base c.cpu).exclusive (image.base base + BitVec.ofNat 64 i) := by
      rintro (h | h)
      · exact c.outputCode image _ ⟨h, belongs⟩
      · exact c.stackCode image _ ⟨h, belongs⟩
    have unchanged := (run.frame c.permissions).2 _ apart
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ unchanged)).trans (c.images.loaded image i hi)
  · intro image
    exact (allPerm_eq_of_perm run.permissions (·.x) _ _).trans (c.images.execute image)

theorem Path.table_cells {base : Addr} (c : Invocation base) {t : CPU} {events : List (List Observation)}
    (run : Path base c.cpu events t) (table : Table) (p : Addr) (belongs : (table.region base).Contains p) :
    t.mem.cells p = c.cpu.mem.cells p := by
  apply (run.frame c.permissions).2 p
  rintro (h | h)
  · exact c.outputTable table p ⟨h, belongs⟩
  · exact c.stackTable table p ⟨h, belongs⟩

theorem Path.modulus {base : Addr} (c : Invocation base) {t : CPU} {events : List (List Observation)}
    (run : Path base c.cpu events t) : readWords t.mem (Table.region base .pool).base = modulusWords := by
  rw [← c.modulus]
  apply words_agree _ _
  · have h := c.tableValid .pool
    change (Table.region base .pool).base.toNat + 56 ≤ 2^64 at h
    change (Table.region base .pool).base.toNat + 48 ≤ 2^64
    omega
  · intro p belongs
    apply run.table_cells c .pool
    change (Table.region base .pool).base.toNat ≤ p.toNat ∧ p.toNat < (Table.region base .pool).base.toNat + 48 at belongs
    exact ⟨belongs.1, by have := belongs.2; change _ < (Table.region base .pool).base.toNat + 56; omega⟩

theorem Path.inverse {base : Addr} (c : Invocation base) {t : CPU} {events : List (List Observation)}
    (run : Path base c.cpu events t) :
    t.mem.read64 ((Table.region base .pool).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
  rw [← c.inverse]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact run.table_cells c .pool _ (caller_region_contains_offset _ (c.tableValid .pool) _
    (by change 48+j.val < 56; have := j.isLt; omega))

theorem Path.powers {base : Addr} (c : Invocation base) {t : CPU} {events : List (List Observation)}
    (run : Path base c.cpu events t) (i : Fin 6) :
    readFp2 t.mem (laneAddr (powers base) i) = table i := by
  rw [← c.powersValue i]
  apply fp2_bytes_agree _ _ (lane_valid (c.tableValid .powers) i)
  exact fun p h => run.table_cells c .powers p (lane_inside (c.tableValid .powers) i p h)

theorem aligned_offset {p : Addr} {n d : Nat} (dvd : d ∣ 2^64)
    (base : p.toNat % d = 0) (offset : n % d = 0) :
    (p + BitVec.ofNat 64 n).toNat % d = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ dvd, BitVec.toNat_ofNat,
    Nat.add_mod _ _ d, Nat.mod_mod_of_dvd _ dvd, base, offset]
  exact Nat.zero_mod _

theorem aligned_lane {p : Addr} (aligned : p.toNat % 8 = 0) (i : Fin 6) :
    (laneAddr p i).toNat % 8 = 0 :=
  aligned_offset (by decide : 8 ∣ 2^64) aligned (by omega)

theorem scratch_aligned {base : Addr} (c : Invocation base) : (scratch c.cpu).toNat % 16 = 0 := by
  unfold scratch
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide

theorem scratch_aligned8 {base : Addr} (c : Invocation base) : (scratch c.cpu).toNat % 8 = 0 := by
  rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), scratch_aligned c]

theorem Path.read_window {base : Addr} (c : Invocation base) {t : CPU} {events : List (List Observation)}
    (run : Path base c.cpu events t) {r : Region}
    (valid : r.Valid) (read : Read r c.cpu.mem) (aligned : r.base.toNat % 8 = 0) :
    BlsFp2Mul.RISCV64.ReadWindow r t.mem := by
  intro off offAligned fit
  exact Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (aligned_offset (by decide : 8 ∣ 2^64) aligned offAligned),
      run.keeps_read _ _ (caller_region_read _ _ valid read _ _ fit)⟩

theorem Path.write_window {base : Addr} (c : Invocation base) {t : CPU} {events : List (List Observation)}
    (run : Path base c.cpu events t) {r : Region}
    (valid : r.Valid) (write : Write r c.cpu.mem) (aligned : r.base.toNat % 8 = 0) :
    BlsFp2Mul.RISCV64.WriteWindow r t.mem := by
  intro off offAligned fit
  exact Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (aligned_offset (by decide : 8 ∣ 2^64) aligned offAligned),
      run.keeps_write _ _ (caller_region_write _ _ valid write _ _ fit)⟩

end Crypto.BlsFp12Frobenius.RISCV64

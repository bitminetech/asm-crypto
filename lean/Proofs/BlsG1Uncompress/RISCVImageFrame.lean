import Proofs.BlsG1Uncompress.RISCVReplay
import Proofs.BlsFpMul.RISCVExit

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell)

/-- A wrapper execution preserves any independently loaded, read-only code image. -/
theorem Replay.keeps_image {base imageBase : Addr} {s t : CPU} {events : List (List Access)}
    {bytes : List (Array UInt8)} (run : Replay base s events t)
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes imageBase s)
    (readonly : ∀ i < byteLength bytes,
      let p := s.mem.perm (imageBase + BitVec.ofNat 64 i)
      (p.w && !p.x) = false) :
    Crypto.Poly1305.RISCV64.loaded bytes imageBase t ∧
      (∀ i < byteLength bytes, let p := t.mem.perm (imageBase + BitVec.ofNat 64 i)
        (p.w && !p.x) = false) := by
  induction run with
  | nil => exact ⟨loaded, readonly⟩
  | @step s t op events fetched grants tail ih =>
    have nextLoaded : Crypto.Poly1305.RISCV64.loaded bytes imageBase (op.step s) := by
      intro i inside
      have same := op.protected_cell s (imageBase + BitVec.ofNat 64 i) grants (readonly i inside)
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (loaded i inside)
    have nextReadonly : ∀ i < byteLength bytes,
        let p := (op.step s).mem.perm (imageBase + BitVec.ofNat 64 i)
        (p.w && !p.x) = false := by
      intro i inside
      simpa only [op.permissions s] using readonly i inside
    exact ih nextLoaded nextReadonly
theorem Replay.permissions {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) : t.mem.perm = s.mem.perm := by
  induction run with
  | nil => rfl
  | @step s t op events fetched grants tail ih => exact ih.trans (funext (op.permissions s))

theorem Replay.keeps_read {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact allowed
  | @step s t op events fetched grants tail ih => exact ih (op.keeps_read s p n allowed)

theorem Replay.keeps_access {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) (access : Access) (allowed : access.permitted s.mem = true) :
    access.permitted t.mem = true := by
  induction run with
  | nil => exact allowed
  | @step s t op events fetched grants tail ih => exact ih (op.permitted_after s access allowed)

theorem Replay.keeps_write {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) (p : Addr) (n : Nat) (allowed : s.mem.canWrite p n = true) :
    t.mem.canWrite p n = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (fun p => congrFun run.permissions p)
    (fun p => p.w && !p.x) p n
  simpa only [Arm64.Memory.canWrite, same] using allowed

theorem Replay.keeps_exec {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) (p : Addr) (n : Nat) (allowed : s.mem.canExec p n = true) :
    t.mem.canExec p n = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (fun p => congrFun run.permissions p) (·.x) p n
  simpa only [Arm64.Memory.canExec, same] using allowed

theorem Replay.keeps_executable_image {base imageBase : Addr} {s t : CPU} {events : List (List Access)}
    {bytes : List (Array UInt8)} (run : Replay base s events t)
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes imageBase s)
    (executable : s.mem.canExec imageBase (byteLength bytes + 2) = true) :
    Crypto.Poly1305.RISCV64.loaded bytes imageBase t ∧
      t.mem.canExec imageBase (byteLength bytes + 2) = true := by
  have readOnly : ∀ i < byteLength bytes,
      let p := s.mem.perm (imageBase + BitVec.ofNat 64 i); (p.w && !p.x) = false := by
    intro i inside
    have exec : (s.mem.perm (imageBase + BitVec.ofNat 64 i)).x = true := by
      have rights := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) imageBase (byteLength bytes + 2)).mp executable
      exact rights i (by omega)
    simp only [exec, Bool.not_true, Bool.and_false]
  exact ⟨(run.keeps_image loaded readOnly).1, run.keeps_exec _ _ executable⟩

theorem Replay.readonly_cell {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op events fetched grants tail ih =>
    have first := op.protected_cell s p grants readonly
    have next : let perm := (op.step s).mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [op.permissions s] using readonly
    exact (ih next).trans first

theorem Replay.readonly_word {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) (p : Addr)
    (readonly : ∀ i : Fin 8, let perm := s.mem.perm (p + BitVec.ofNat 64 i.val); (perm.w && !perm.x) = false) :
    t.mem.read64 p = s.mem.read64 p := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  exact run.readonly_cell _ (readonly i)

theorem Replay.readonly_limbs {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) (p : Addr)
    (readonly : ∀ i < 48, let perm := s.mem.perm (p + BitVec.ofNat 64 i); (perm.w && !perm.x) = false) :
    Crypto.BlsFpMul.RISCV64.readLimbs t.mem p = Crypto.BlsFpMul.RISCV64.readLimbs s.mem p := by
  have each (off : Nat) (fits : off + 8 ≤ 48) :
      t.mem.read64 (p + BitVec.ofNat 64 off) = s.mem.read64 (p + BitVec.ofNat 64 off) := by
    apply run.readonly_word
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readonly (off + i.val) (by have := i.isLt; omega)
  simp only [Crypto.BlsFpMul.RISCV64.readLimbs]
  have first := each 0 (by omega)
  simp only [BitVec.add_zero] at first
  rw [first, each 8 (by omega), each 16 (by omega), each 24 (by omega),
    each 32 (by omega), each 40 (by omega)]

end Crypto.BlsG1Uncompress.RISCV64

import Proofs.BlsFp2SignBit.RISCVStandardExterior

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Poly1305.RISCV64 (Op Replay loaded)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (permission_frame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {base : Addr} {s t : CPU} {events : List (List Access)}

theorem LinkedRun.scope_permissions (run : LinkedRun base s events t) {footprint : BorrowScope}
    (initial : ScopedPermissions footprint s.mem) : ScopedPermissions footprint t.mem :=
  initial.preserved run.permissions

theorem LinkedRun.allowed (run : LinkedRun base s events t) {footprint : BorrowScope}
    (initial : ScopedPermissions footprint s.mem) : Allowed footprint events := by
  induction run with
  | done => simp [Allowed]
  | segment head _ ih =>
    intro e seen
    rcases List.mem_append.mp seen with start | rest
    · exact head.borrowed_accesses initial e start
    · exact ih (permission_frame head initial) e rest

theorem LinkedRun.keeps_scope_exterior (run : LinkedRun base s events t) {footprint : BorrowScope}
    (initial : ScopedPermissions footprint s.mem) (p : Addr) (outside : ¬footprint.exclusive p) :
    t.mem.cells p = s.mem.cells p :=
  run.outside p (fun event here access included write => outside ((run.allowed initial event here access included).2.1 p write))

private theorem read_replay {bytes : List (Array UInt8)} {b : Addr} {s t : CPU}
    {ops : List Op} {found : List (List Access)} (run : Replay bytes b s ops found t) (p : Addr) (n : Nat)
    (initial : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact initial
  | @step s t op tail events _ _ _ ih => exact ih ((op.memory_grants s p n).2 initial)

theorem LinkedRun.keeps_read (run : LinkedRun base s events t) (p : Addr) (bytes : Nat)
    (initial : s.mem.canRead p bytes = true) : t.mem.canRead p bytes = true := by
  induction run with
  | done => exact initial
  | segment head _ ih => exact ih (read_replay head p bytes initial)

theorem LinkedRun.keeps_write (run : LinkedRun base s events t) (p : Addr) (bytes : Nat)
    (initial : s.mem.canWrite p bytes = true) : t.mem.canWrite p bytes = true := by
  unfold Arm64.Memory.canWrite at *
  rwa [allPerm_eq_of_perm run.permissions]

theorem LinkedRun.keeps_exec (run : LinkedRun base s events t) (p : Addr) (bytes : Nat)
    (initial : s.mem.canExec p bytes = true) : t.mem.canExec p bytes = true := by
  unfold Arm64.Memory.canExec at *
  rwa [allPerm_eq_of_perm run.permissions]

variable {c : Invocation base} {out : CPU}

theorem Invocation.keeps_image (c : Invocation base) (run : LinkedRun base c.cpu events out) (r : Image) :
    loaded r.bytes (r.address base) out := by
  intro i hi
  have shared : (scope base c.cpu).shared (r.address base + BitVec.ofNat 64 i) :=
    .inl ⟨r, caller_region_contains_offset _ (c.imageValid r) i (by change i < byteLength r.bytes + 2; omega)⟩
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ (run.keeps_scope_exterior c.permissions _ (c.scopeSeparated _ shared)))).trans
    (c.images r i hi)

theorem Invocation.keeps_word (c : Invocation base) (run : LinkedRun base c.cpu events out)
    (r : Region) (valid : r.Valid) (held : ∀ p, r.Contains p → (scope base c.cpu).shared p)
    (off : Nat) (fit : off + 8 ≤ r.bytes) :
    out.mem.read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  apply run.keeps_scope_exterior c.permissions
  apply c.scopeSeparated
  apply held
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have bound := i.isLt; omega)

theorem Invocation.keeps_limbs (c : Invocation base) (run : LinkedRun base c.cpu events out)
    (r : Region) (valid : r.Valid) (held : ∀ p, r.Contains p → (scope base c.cpu).shared p) (fit : 48 ≤ r.bytes) :
    readLimbs out.mem r.base = readLimbs c.cpu.mem r.base := by
  have first := c.keeps_word run r valid held 0 (by omega)
  simp only [BitVec.add_zero] at first
  unfold readLimbs
  rw [first, c.keeps_word run r valid held 8 (by omega), c.keeps_word run r valid held 16 (by omega),
    c.keeps_word run r valid held 24 (by omega), c.keeps_word run r valid held 32 (by omega),
    c.keeps_word run r valid held 40 (by omega)]

theorem Invocation.keeps_coefficient (c : Invocation base) (run : LinkedRun base c.cpu events out) (upper : Bool) :
    readLimbs out.mem (coefficient c.cpu upper).base = readLimbs c.cpu.mem (coefficient c.cpu upper).base := by
  have fit : (if upper then 48 else 0) + 48 ≤ (inputRegion c.cpu).bytes := by
    change (if upper then 48 else 0) + 48 ≤ 96
    cases upper <;> decide
  exact c.keeps_limbs run _ (regionSlice_valid _ _ _ c.inputValid fit)
    (fun p here => .inr (.inr (.inl (regionSlice_inside _ _ _ c.inputValid fit p here)))) (by decide : 48 ≤ 48)

end Crypto.BlsFp2SignBit.RISCV64.StandardCall

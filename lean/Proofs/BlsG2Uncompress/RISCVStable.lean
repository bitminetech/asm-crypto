import Proofs.BlsG2Uncompress.RISCVReplay
import Proofs.BlsG2Uncompress.RISCVParserPair

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell)

open Crypto.Poly1305.RISCV64 (CodeGrants)

structure Stable (s t : CPU) : Prop where
  permissions : t.mem.perm = s.mem.perm
  keeps_read : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true
  readonly_cell : ∀ p, ((s.mem.perm p).w && !(s.mem.perm p).x) = false → t.mem.cells p = s.mem.cells p

variable {s t u : CPU} {base : Addr} {events : List (List Access)}

theorem Stable.refl (s : CPU) : Stable s s := ⟨rfl, fun _ _ h => h, fun _ _ => rfl⟩

theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.permissions.trans a.permissions, fun p n h => b.keeps_read p n (a.keeps_read p n h),
    fun p h => (b.readonly_cell p (by rwa [a.permissions])).trans (a.readonly_cell p h)⟩

theorem Replay.stable (path : Replay base s events t) : Stable s t := by
  induction path with
  | nil => exact .refl _
  | @step s t op events fetched grants tail ih =>
    exact Stable.trans ⟨funext (op.permissions s), op.keeps_read s,
      fun p => op.protected_cell s p grants⟩ ih

theorem poly_stable {bytes ops} (path : Crypto.Poly1305.RISCV64.Replay bytes base s ops events t) :
    Stable s t := by
  induction path with
  | nil => exact .refl _
  | @step s t op code events fetched grants tail ih =>
    exact Stable.trans ⟨funext (op.permissions s), fun p n => (op.memory_grants s p n).2,
      fun p => op.protected_cell s p grants⟩ ih

theorem ParserRun.stable (path : ParserRun base s events t) : Stable s t := by
  cases path with
  | reject path => exact poly_stable path
  | accept a b d => exact ((poly_stable a).trans (poly_stable b)).trans (poly_stable d)

theorem Stable.keeps_image {imageBase : Addr} {bytes : List (Array UInt8)} (run : Stable s t)
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes imageBase s)
    (readonly : ∀ i < byteLength bytes,
      let p := s.mem.perm (imageBase + BitVec.ofNat 64 i)
      (p.w && !p.x) = false) :
    Crypto.Poly1305.RISCV64.loaded bytes imageBase t := by
  intro i inside
  have same := run.readonly_cell _ (readonly i inside)
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (loaded i inside)

theorem Stable.keeps_write (run : Stable s t) (p : Addr) (n : Nat) (allowed : s.mem.canWrite p n = true) :
    t.mem.canWrite p n = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (fun p => congrFun run.permissions p)
    (fun p => p.w && !p.x) p n
  simpa only [Arm64.Memory.canWrite, same] using allowed

theorem Stable.keeps_exec (run : Stable s t) (p : Addr) (n : Nat) (allowed : s.mem.canExec p n = true) :
    t.mem.canExec p n = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (fun p => congrFun run.permissions p) (·.x) p n
  simpa only [Arm64.Memory.canExec, same] using allowed

theorem Stable.keeps_executable_image {imageBase : Addr}
    {bytes : List (Array UInt8)} (run : Stable s t)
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
  exact ⟨run.keeps_image loaded readOnly, run.keeps_exec _ _ executable⟩

theorem Stable.readonly_word (run : Stable s t) (p : Addr)
    (readonly : ∀ i : Fin 8, let perm := s.mem.perm (p + BitVec.ofNat 64 i.val); (perm.w && !perm.x) = false) :
    t.mem.read64 p = s.mem.read64 p := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  exact run.readonly_cell _ (readonly i)

theorem Stable.readonly_limbs (run : Stable s t) (p : Addr)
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

theorem Stable.wrapper (h : Stable s t) (image : CodeLoadedAt base s)
    (grants : CodeGrants riscvInstructions base s) :
    CodeLoadedAt base t ∧ CodeGrants riscvInstructions base t := by
  refine ⟨⟨?_, ?_⟩, grants.align, h.keeps_exec _ _ grants.executable⟩
  · intro i inside
    have same := h.readonly_cell _ (image.readOnly i inside)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (image.bytes i inside)
  · intro i inside
    rw [h.permissions]
    exact image.readOnly i inside

#print axioms Stable.refl
#print axioms Stable.trans
#print axioms Replay.stable
#print axioms poly_stable
#print axioms ParserRun.stable
#print axioms Stable.keeps_image
#print axioms Stable.keeps_write
#print axioms Stable.keeps_exec
#print axioms Stable.keeps_executable_image
#print axioms Stable.readonly_word
#print axioms Stable.readonly_limbs
#print axioms Stable.wrapper

end Crypto.BlsG2Uncompress.RISCV64

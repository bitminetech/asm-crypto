import Proofs.BlsG1Uncompress.RISCVLinkedReplay
import Proofs.BlsG1Uncompress.RISCVImageFrame

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell)

/-- Every linked wrapper or child step preserves the wrapper image and execute grants. -/
theorem LinkedReplay.keeps_wrapper {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay base children s events t)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    CodeLoadedAt base t ∧ CodeGrants riscvInstructions base t := by
  induction run with
  | nil => exact ⟨image, entry⟩
  | @wrapper s t op events fetched grants tail ih =>
    have next := image.after_step grants
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x)
      base (byteLength riscvInstructions)
    have permits : CodeGrants riscvInstructions base (op.step s) :=
      ⟨entry.align, by simpa only [Arm64.Memory.canExec, same] using entry.executable⟩
    exact ih next permits
  | @child s t op events bytes addr member fetched grants tail ih =>
    have next : CodeLoadedAt base (op.step s) := by
      constructor
      · intro i inside
        have cell := op.protected_cell s (base + BitVec.ofNat 64 i) grants (image.readOnly i inside)
        exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell)).trans (image.bytes i inside)
      · intro i inside
        simpa only [op.permissions s] using image.readOnly i inside
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x)
      base (byteLength riscvInstructions)
    have permits : CodeGrants riscvInstructions base (op.step s) :=
      ⟨entry.align, by simpa only [Arm64.Memory.canExec, same] using entry.executable⟩
    exact ih next permits
theorem LinkedReplay.keeps_read {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay base children s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact allowed
  | @wrapper s t op events fetched grants tail ih => exact ih (op.keeps_read s p n allowed)
  | @child s t op events bytes addr member fetched grants tail ih => exact ih ((op.memory_grants s p n).2 allowed)

theorem LinkedReplay.keeps_access {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay base children s events t)
    (access : Access) (allowed : access.permitted s.mem = true) : access.permitted t.mem = true := by
  induction run with
  | nil => exact allowed
  | @wrapper s t op events fetched grants tail ih => exact ih (op.permitted_after s access allowed)
  | @child s t op events bytes addr member fetched grants tail ih =>
    exact ih ((Crypto.AES128CTR.RISCV64.Op.core op).permitted_after s access allowed)

theorem LinkedReplay.keeps_write {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay base children s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canWrite p n = true) : t.mem.canWrite p n = true := by
  induction run with
  | nil => exact allowed
  | @wrapper s t op events fetched grants tail ih =>
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (fun p => p.w && !p.x) p n
    apply ih
    simpa only [Arm64.Memory.canWrite, same] using allowed
  | @child s t op events bytes addr member fetched grants tail ih =>
    apply ih
    exact (op.memory_grants s p n).1.trans allowed

theorem LinkedReplay.keeps_image {base imageBase : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} {bytes : List (Array UInt8)}
    (run : LinkedReplay base children s events t)
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes imageBase s)
    (readonly : ∀ i < byteLength bytes,
      let p := s.mem.perm (imageBase + BitVec.ofNat 64 i); (p.w && !p.x) = false) :
    Crypto.Poly1305.RISCV64.loaded bytes imageBase t ∧
      (∀ i < byteLength bytes, let p := t.mem.perm (imageBase + BitVec.ofNat 64 i); (p.w && !p.x) = false) := by
  induction run with
  | nil => exact ⟨loaded, readonly⟩
  | @wrapper s t op events fetched grants tail ih =>
    have next : Crypto.Poly1305.RISCV64.loaded bytes imageBase (op.step s) := by
      intro i inside
      have cell := op.protected_cell s (imageBase + BitVec.ofNat 64 i) grants (readonly i inside)
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell)).trans (loaded i inside)
    have perm : ∀ i < byteLength bytes, let p := (op.step s).mem.perm (imageBase + BitVec.ofNat 64 i); (p.w && !p.x) = false := by
      intro i inside; simpa only [op.permissions s] using readonly i inside
    exact ih next perm
  | @child s t op events code addr member fetched grants tail ih =>
    have next : Crypto.Poly1305.RISCV64.loaded bytes imageBase (op.step s) := by
      intro i inside
      have cell := op.protected_cell s (imageBase + BitVec.ofNat 64 i) grants (readonly i inside)
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell)).trans (loaded i inside)
    have perm : ∀ i < byteLength bytes, let p := (op.step s).mem.perm (imageBase + BitVec.ofNat 64 i); (p.w && !p.x) = false := by
      intro i inside; simpa only [op.permissions s] using readonly i inside
    exact ih next perm

theorem LinkedReplay.keeps_exec {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay base children s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canExec p n = true) : t.mem.canExec p n = true := by
  induction run with
  | nil => exact allowed
  | @wrapper s t op events fetched grants tail ih =>
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) p n
    apply ih
    simpa only [Arm64.Memory.canExec, same] using allowed
  | @child s t op events bytes addr member fetched grants tail ih =>
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) p n
    apply ih
    simpa only [Arm64.Memory.canExec, same] using allowed

theorem LinkedReplay.keeps_executable_image {base imageBase : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} {bytes : List (Array UInt8)}
    (run : LinkedReplay base children s events t)
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes imageBase s)
    (executable : s.mem.canExec imageBase (byteLength bytes + 2) = true) :
    Crypto.Poly1305.RISCV64.loaded bytes imageBase t ∧ t.mem.canExec imageBase (byteLength bytes + 2) = true := by
  have readonly : ∀ i < byteLength bytes, let p := s.mem.perm (imageBase + BitVec.ofNat 64 i); (p.w && !p.x) = false := by
    intro i inside
    have exec : (s.mem.perm (imageBase + BitVec.ofNat 64 i)).x = true := by
      have rights := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) imageBase (byteLength bytes + 2)).mp executable
      exact rights i (by omega)
    simp only [exec, Bool.not_true, Bool.and_false]
  exact ⟨(run.keeps_image loaded readonly).1, run.keeps_exec _ _ executable⟩

theorem LinkedReplay.readonly_cell {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay base children s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @wrapper s t op events fetched grants tail ih =>
    have first := op.protected_cell s p grants readonly
    have next : let perm := (op.step s).mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [op.permissions s] using readonly
    exact (ih next).trans first
  | @child s t op events bytes addr member fetched grants tail ih =>
    have first := op.protected_cell s p grants readonly
    have next : let perm := (op.step s).mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [op.permissions s] using readonly
    exact (ih next).trans first

theorem LinkedReplay.readonly_word {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay base children s events t) (p : Addr)
    (readonly : ∀ i : Fin 8, let perm := s.mem.perm (p + BitVec.ofNat 64 i.val); (perm.w && !perm.x) = false) :
    t.mem.read64 p = s.mem.read64 p := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  exact run.readonly_cell _ (readonly i)

theorem LinkedReplay.readonly_limbs {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay base children s events t) (p : Addr)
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
  rw [first, each 8 (by omega), each 16 (by omega), each 24 (by omega), each 32 (by omega), each 40 (by omega)]

end Crypto.BlsG1Uncompress.RISCV64

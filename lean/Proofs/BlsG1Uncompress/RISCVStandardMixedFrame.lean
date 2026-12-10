import Proofs.BlsG1Uncompress.RISCVStandardMixedReplay

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)

private theorem linked_perm {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay base children s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @wrapper s t op events fetched grants tail ih => exact ih.trans (op.permissions s p)
  | child member fetched grants tail ih => exact ih.trans (by apply Crypto.Poly1305.RISCV64.Op.permissions)

private theorem scalar_perm {bytes : List (Array UInt8)} {base : Addr}
    {s t : CPU} {events : List (List Access)} (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | step fetched grants tail ih => exact ih.trans (by apply Crypto.AES128CTR.RISCV64.Op.permissions)

theorem StandardMixedReplay.perm {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | poly front tail ih => exact ih.trans (linked_perm front p)
  | scalar member front tail ih => exact ih.trans (scalar_perm front p)

private theorem scalar_readonly_cell {bytes : List (Array UInt8)} {base : Addr}
    {s t : CPU} {events : List (List Access)} (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op events fetched grants tail ih =>
    have first := op.protected_cell s p grants readonly
    have next : let perm := (op.step s).mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [op.permissions s] using readonly
    exact (ih next).trans first

theorem StandardMixedReplay.readonly_cell {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @poly s mid u a b front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [linked_perm front p] using readonly
    exact (ih next).trans (front.readonly_cell p readonly)
  | @scalar s mid u a b bytes addr member front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [scalar_perm front p] using readonly
    exact (ih next).trans (scalar_readonly_cell front p readonly)


theorem StandardMixedReplay.keeps_read {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  have scalarRead {bytes : List (Array UInt8)} {addr : Addr} {u v : CPU} {ev : List (List Access)}
      (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes addr u ev v)
      (access : u.mem.canRead p n = true) : v.mem.canRead p n = true := by
    induction path with
    | nil => exact access
    | @step u v op ev fetched grants tail ih => exact ih (op.keeps_read u p n access)
  induction run with
  | nil => exact allowed
  | poly front tail ih => exact ih (front.keeps_read p n allowed)
  | scalar member front tail ih => exact ih (scalarRead front allowed)

theorem StandardMixedReplay.keeps_write {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canWrite p n = true) : t.mem.canWrite p n = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.perm (fun p => p.w && !p.x) p n
  simpa only [Arm64.Memory.canWrite, same] using allowed

theorem StandardMixedReplay.keeps_exec {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canExec p n = true) : t.mem.canExec p n = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.perm (·.x) p n
  simpa only [Arm64.Memory.canExec, same] using allowed

theorem StandardMixedReplay.readonly_word {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t) (p : Addr)
    (readonly : ∀ i : Fin 8, let perm := s.mem.perm (p + BitVec.ofNat 64 i.val); (perm.w && !perm.x) = false) :
    t.mem.read64 p = s.mem.read64 p := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  exact run.readonly_cell _ (readonly i)

theorem StandardMixedReplay.readonly_limbs {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t) (p : Addr)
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


theorem StandardMixedReplay.keeps_executable_image {base imageBase : Addr}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} {bytes : List (Array UInt8)}
    (run : StandardMixedReplay base polyChildren scalarChildren s events t)
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes imageBase s)
    (executable : s.mem.canExec imageBase (Crypto.Keccak256.byteLength bytes + 2) = true) :
    Crypto.Poly1305.RISCV64.loaded bytes imageBase t ∧
      t.mem.canExec imageBase (Crypto.Keccak256.byteLength bytes + 2) = true := by
  refine ⟨?_, run.keeps_exec _ _ executable⟩
  intro i inside
  have exec : (s.mem.perm (imageBase + BitVec.ofNat 64 i)).x = true := by
    have rights := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) imageBase
      (Crypto.Keccak256.byteLength bytes + 2)).mp executable
    exact rights i (by omega)
  have readonly : let perm := s.mem.perm (imageBase + BitVec.ofNat 64 i); (perm.w && !perm.x) = false := by
    simp only [exec, Bool.not_true, Bool.and_false]
  have cell := run.readonly_cell _ readonly
  exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ cell)).trans (loaded i inside)


theorem StandardMixedReplay.keeps_wrapper {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t)
    (image : CodeLoadedAt base s) (entry : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base s) :
    CodeLoadedAt base t ∧ Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base t := by
  refine ⟨?_, ⟨entry.align, run.keeps_exec _ _ entry.executable⟩⟩
  constructor
  · intro i inside
    have cell := run.readonly_cell (base + BitVec.ofNat 64 i) (image.readOnly i inside)
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ cell)).trans (image.bytes i inside)
  · intro i inside
    simpa only [run.perm] using image.readOnly i inside

end Crypto.BlsG1Uncompress.RISCV64

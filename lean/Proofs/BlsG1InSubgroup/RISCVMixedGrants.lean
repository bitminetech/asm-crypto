import Proofs.BlsG1InSubgroup.RISCVMixedRun

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open LeanRV64D (instruction)

private theorem scheduled_permissions {α : Type}
    {project : Nat × instruction → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {m n : Machine} {s t : CPU} {events : List (List Access)}
    (run : OpSchedule project width apply observe env tick m s events n t)
    (permission : ∀ op cur a, (apply op cur).mem.perm a = cur.mem.perm a)
    (a : Addr) (held : P a) : t.mem.perm a = s.mem.perm a := by
  induction run with
  | nil => rfl
  | @cons tick m next final s out op ast events decoded projection step tail ih =>
    rw [ih, permission]
    change (env.advance tick s).perm a = s.mem.perm a
    unfold Arm64.Memory.perm
    rw [← env.preserves tick s a held]

theorem MixedRun.permissions {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {events : List (List Access)}
    (run : MixedRun env tick m s events n t) (a : Addr) (held : P a) :
    t.mem.perm a = s.mem.perm a := by
  induction run with
  | nil => rfl
  | poly head _ ih =>
    exact ih.trans (scheduled_permissions head Crypto.Poly1305.RISCV64.Op.permissions a held)
  | aes head _ ih =>
    exact ih.trans (scheduled_permissions head Crypto.AES128CTR.RISCV64.Op.permissions a held)
  | scalar head _ ih =>
    exact ih.trans (scheduled_permissions head Crypto.X25519.Invert.RISCV64.Op.permissions a held)

private theorem scheduled_read {α : Type}
    {project : Nat × instruction → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {m n : Machine} {s t : CPU} {events : List (List Access)}
    (run : OpSchedule project width apply observe env tick m s events n t)
    (read : ∀ op cur a, cur.mem.canRead a 1 = true → (apply op cur).mem.canRead a 1 = true)
    (a : Addr) (held : P a) (allowed : s.mem.canRead a 1 = true) : t.mem.canRead a 1 = true := by
  induction run with
  | nil => exact allowed
  | @cons tick m next final s out op ast events decoded projection step tail ih =>
    apply ih
    apply read
    change (env.advance tick s).canRead a 1 = true
    rw [Crypto.ARM64.Imported.canRead_cells_eq (env.advance tick s) s.mem a 1 (by
      intro off fits
      have zero : off = 0 := by omega
      simpa [zero] using (env.preserves tick s a held).symm)]
    exact allowed

theorem MixedRun.read_byte {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {events : List (List Access)}
    (run : MixedRun env tick m s events n t) (a : Addr) (held : P a)
    (allowed : s.mem.canRead a 1 = true) : t.mem.canRead a 1 = true := by
  induction run with
  | nil => exact allowed
  | poly head _ ih =>
    exact ih (scheduled_read head (fun op cur p => (op.memory_grants cur p 1).2) a held allowed)
  | aes head _ ih =>
    exact ih (scheduled_read head (fun op cur p => op.keeps_read cur p 1) a held allowed)
  | scalar head _ ih =>
    apply ih (scheduled_read head ?_ a held allowed)
    intro op cur p readable
    cases op with
    | core op => exact op.keeps_read cur p 1 readable
    | shiftRight => exact readable

#print axioms MixedRun.permissions
#print axioms MixedRun.read_byte

end Crypto.BlsG1InSubgroup.RISCV64

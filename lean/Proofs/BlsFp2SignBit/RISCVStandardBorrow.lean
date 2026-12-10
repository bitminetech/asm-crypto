import Proofs.BlsFp2SignBit.RISCVStandardResources

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Memory MemorySchedule BorrowAgreement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (SameCellsOn)

def stationary (footprint : Addr → Prop) : MemorySchedule footprint where
  advance := fun _ s => s.mem
  preserves := fun _ _ _ _ => rfl

private theorem write_ident (s : CPU) : s.write s.mem = s := by cases s; rfl

private theorem unschedule {bytes : List (Array UInt8)} {base : Addr} {footprint : Addr → Prop} {tick : Nat}
    {s t : CPU} {ops : List Op} {events : List (List Access)}
    (path : ScheduledExecution bytes base (stationary footprint) tick s ops events t) :
    Replay bytes base s ops events t := by
  induction path with
  | nil => exact .nil _
  | step loaded grants _ ih =>
    simp only [stationary, write_ident] at loaded grants ih ⊢
    exact .step loaded grants ih

theorem rebase {bytes : List (Array UInt8)} {base : Addr} {scope : BorrowScope} {s t actual : CPU}
    {ops : List Op} {events : List (List Access)} (serial : Replay bytes base s ops events t)
    (permissions : ScopedPermissions scope s.mem) (same : BorrowAgreement scope.protected s actual)
    (image : ∀ i < byteLength bytes, scope.protected (base + BitVec.ofNat 64 i)) :
    ∃ out, Replay bytes base actual ops events out ∧ BorrowAgreement scope.protected t out := by
  have allowed := serial.borrowed_accesses permissions
  obtain ⟨out, scheduled, paired⟩ := serial.scheduled (stationary scope.protected) 0 same
    (fun e seen a hit => within_scope (allowed e seen a hit)) image
  exact ⟨out, unschedule scheduled, paired⟩

noncomputable def confinedMemory (scope : BorrowScope) (m : Arm64.Memory) : Arm64.Memory :=
  ⟨updateUnborrowed scope m.cells (fun _ => none)⟩

noncomputable def confined (scope : BorrowScope) (cpu : CPU) : CPU := cpu.write (confinedMemory scope cpu.mem)

theorem confined_agrees (scope : BorrowScope) (cpu : CPU) : BorrowAgreement scope.protected (confined scope cpu) cpu := by
  exact ⟨rfl, rfl, updateUnborrowed_keeps scope cpu.mem.cells (fun _ => none)⟩

theorem confined_permissions (scope : BorrowScope) (cpu : CPU)
    (writes : ∀ p, scope.protected p → ((cpu.mem.perm p).w && !(cpu.mem.perm p).x) = true → scope.exclusive p) :
    ScopedPermissions scope (confined scope cpu).mem := by
  have same (p : Addr) (inside : scope.protected p) : (confined scope cpu).mem.perm p = cpu.mem.perm p := by
    unfold Arm64.Memory.perm
    rw [(confined_agrees scope cpu).memory p inside]
  have missing (p : Addr) (outside : ¬scope.protected p) : (confined scope cpu).mem.perm p = none := by
    simp [confined, confinedMemory, updateUnborrowed, Arm64.Memory.perm, outside]
  refine ⟨?_, ?_, ?_⟩
  · intro p has
    by_contra outside
    simp [missing p outside] at has
  · intro p has
    by_contra outside
    simp [missing p outside] at has
  · intro p has
    by_cases inside : scope.protected p
    · rw [same p inside] at has
      exact writes p inside has
    · simp [missing p inside] at has

end Crypto.BlsFp2SignBit.RISCV64.StandardCall

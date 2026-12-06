import Proofs.BlsFp2Inverse.RISCVInvocation
import Proofs.BlsFp2Neg.RISCVLeaf
import Proofs.BlsFp2Square.RISCVSchedule

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded Replay Scheduled SailRun CheckedSailImage checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm within_scope)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 18000

structure Mapped (base : Addr) (cpu : CPU) : Prop where
  encoded : ∀ i, Loaded (codeBytes i) (codeBase base i) cpu.mem
  executable : ∀ i, cpu.mem.canExec (codeBase base i) (byteLength (codeBytes i) + 2) = true

theorem Mapped.initial {base : Addr} (c : Invocation base) : Mapped base c.cpu :=
  ⟨c.encoded, fun i => (c.placement i).executable⟩

theorem Mapped.grants {base : Addr} (c : Invocation base) {s : CPU} (mapping : Mapped base s) (i : Image) :
    CodeGrants (codeBytes i) (codeBase base i) s := by
  refine ⟨c.alignedCode i, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro j fits
  exact (allPerm_true_iff _ _ _ _).mp (mapping.executable i) j (by omega)

theorem Mapped.step {base : Addr} {s : CPU} (mapping : Mapped base s) (op : Op)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) :
    Mapped base (op.step s) := by
  refine ⟨?_, ?_⟩
  · intro i j fits
    let p := codeBase base i + BitVec.ofNat 64 j
    have fetched := (allPerm_true_iff _ _ _ _).mp (mapping.executable i) j (by omega)
    change (s.mem.perm p).x = true at fetched
    have unchanged := op.protected_cell s p grants (by simp [fetched])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ unchanged)).trans (mapping.encoded i j fits)
  · intro i
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions s) (·.x)]
    exact mapping.executable i

theorem mapped_after {base address : Addr} {bytes : List (Array UInt8)} {s t : CPU}
    {trace : List (List Access)} (path : Replay bytes address s trace t) (mapping : Mapped base s) :
    Mapped base t := by
  induction path with
  | nil => exact mapping
  | step _ granted _ ih => exact ih (mapping.step _ granted)

theorem segment_permissions {bytes : List (Array UInt8)} {address : Addr} {s t : CPU} {trace : List (List Access)}
    (path : Replay bytes address s trace t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih.trans (Op.permissions _ _ p)

theorem image_held {base : Addr} (c : Invocation base) (i : Image) (off : Nat)
    (fits : off < byteLength (codeBytes i) + 2) :
    (scope base c.cpu).protected (codeBase base i + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨i, caller_region_contains_offset (codeArea base i) (c.placement i).window.noWrap off fits⟩)

theorem wrapper_call {base : Addr} (c : Invocation base) {s : CPU} (mapping : Mapped base s) (site : Site)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    Replay riscvInstructions base s (observations (arguments site ++ [call site]) s) (entered site s) :=
  call_path site (mapping.encoded .wrapper) (mapping.grants c .wrapper) pc

theorem realize_segment {base : Addr} {c : Invocation base} {i : Image} {s t current : CPU}
    {events : List (List Access)} (path : Replay (codeBytes i) (codeBase base i) s events t)
    (certified : CheckedSailImage (codeBytes i)) (mapping : Mapped base s)
    (permissions : ScopedPermissions c.ambient s.mem)
    (env : MemorySchedule c.ambient.protected) (tick : Nat)
    (agree : BorrowAgreement c.ambient.protected s current)
    (ram : ∀ p, c.ambient.protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ final out, SailRun env tick machine current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement c.ambient.protected t out := by
  have held (off : Nat) (fits : off < byteLength (codeBytes i) + 2) :
      c.ambient.protected (codeBase base i + BitVec.ofNat 64 off) :=
    c.ambientIncludes _ (image_held c i off fits)
  have borrowed := path.borrowed_accesses permissions
  obtain ⟨out, scheduled, result⟩ := path.scheduled env tick agree
    (fun e he a ha => within_scope (borrowed e he a ha)) (fun j h => held j (by omega))
  have scheduleCode : ScheduledCode env (codeBytes i) (codeBase base i) current := by
    refine ⟨?_, ⟨(c.placement i).window, ?_, certified.packed⟩,
      fun off fits => held off (by omega), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans (mapping.encoded i j fits)
    · have same (j : Nat) (fits : j < byteLength (codeBytes i) + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans (mapping.executable i)
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength (codeBytes i) + 2) :=
        env.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨final, sail, related, stable⟩ := scheduled.to_sail certified scheduleCode ram borrowed board state
  exact ⟨final, out, sail, related, stable, result⟩

end Crypto.BlsFp2Inverse.RISCV64

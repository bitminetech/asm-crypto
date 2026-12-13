import Proofs.BlsFp6MulVStandard.RISCVLinked
import Proofs.ModularAdd.RISCVSail

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Scheduled SailRun)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.RISCV64.SailPort

structure HoldsImage (start : CPU) (scope : BorrowScope) : Prop where
  held : ∀ (image : Image) (i : Nat), i < byteLength image.bytes + 2 →
    scope.protected (image.addr start + BitVec.ofNat 64 i)

inductive ScheduledPath (start : CPU) {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : ScheduledPath start env tick s [] s
  | segment {tick : Nat} {s mid out : CPU} {head rest : List (List Access)} (image : Image)
      (places : Placed start s)
      (front : Scheduled image.bytes (image.addr start) env tick s head mid)
      (tail : ScheduledPath start env (tick + head.length) mid rest out) :
      ScheduledPath start env tick s (head ++ rest) out

private theorem Replay.preserve_scope {bytes : List (Array UInt8)} {base : Addr}
    {s t : CPU} {events : List (List Access)} (segment : Replay bytes base s events t)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem := by
  induction segment with
  | nil => exact permissions
  | @step s _ op _ _ _ _ ih => exact ih (permissions.preserved (op.permissions s))

theorem Path.borrowed_accesses {start s t : CPU} {events : List (List Access)} (path : Path start s events t)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | segment image head _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with before | after
    · exact head.borrowed_accesses permissions e before
    · exact ih (Replay.preserve_scope head permissions) e after

private theorem Placed.of_agreement {start s t : CPU} (mapping : Placed start s)
    {scope : BorrowScope} (holds : HoldsImage start scope)
    (agreement : BorrowAgreement scope.protected s t) : Placed start t := by
  refine ⟨?_, ?_, ?_, mapping.even⟩
  · intro image i hi
    have held := holds.held image i (by omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (agreement.memory _ held).symm)).trans
      (mapping.image image i hi)
  · intro image
    have shared (i : Nat) (hi : i < byteLength image.bytes + 2) :=
      agreement.memory _ (holds.held image i hi)
    exact (canExec_cells_eq _ _ _ _ shared).symm.trans (mapping.exec image)
  · intro i fit
    have two : Crypto.BlsFp6MulVStandard.Image.riscvReturnFetchSuffix.size = 2 := rfl
    have held := holds.held .wrapper (byteLength (Image.bytes .wrapper) + i) (by omega)
    exact (read8_of_cell _ (agreement.memory _ held).symm).trans (mapping.wrapperFetchSuffix i fit)

set_option maxRecDepth 10000 in
theorem Path.scheduled {start s t u : CPU} {events : List (List Access)} (path : Path start s events t)
    {scope : BorrowScope} (env : MemorySchedule scope.protected) (tick : Nat)
    (places : Placed start s) (held : HoldsImage start scope) (agreement : BorrowAgreement scope.protected s u)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) :
    ∃ out, ScheduledPath start env tick u events out ∧ BorrowAgreement scope.protected t out := by
  induction path generalizing u tick with
  | nil => exact ⟨u, .nil tick u, agreement⟩
  | @segment s next _ head tail image front _ ih =>
    have actualPlaces := places.of_agreement held agreement
    obtain ⟨intermediate, scheduledHead, agreementHead⟩ := front.scheduled env tick agreement
      (fun e he a ha => within_scope (rights e (List.mem_append_left _ he) a ha))
      (fun i hi => held.held image i (by omega))
    obtain ⟨final, scheduledTail, agreementFinal⟩ := ih (tick + head.length)
      ((Path.segment image front (.nil next)).keeps_placed places) agreementHead
      (fun e he => rights e (List.mem_append_right _ he))
    exact ⟨final, .segment image actualPlaces scheduledHead scheduledTail, agreementFinal⟩

private theorem sail_append {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {m n k : Machine} {s t u : CPU} {x y : List (List Access)}
    (one : SailRun env tick m s x n t)
    (two : SailRun env (tick + x.length) n t y k u) :
    SailRun env tick m s (x ++ y) k u := by
  induction one with
  | nil => exact two
  | @cons tick m next final s out op ast events decoded projection executed _ ih =>
    have rest : SailRun env (tick + 1 + events.length) final out y k u := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm events.length 1] using two
    exact .cons decoded projection executed (ih rest)

structure SailPlacement (start : CPU) (scope : BorrowScope) where
  held : HoldsImage start scope
  code : ∀ image : Image, RAMWindow (image.addr start) (byteLength image.bytes + 2)
  data : ∀ p, scope.protected p → RAMWindow p 1

set_option maxRecDepth 10000 in
theorem ScheduledPath.to_sail {start s out : CPU} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {events : List (List Access)} (call : ScheduledPath start env tick s events out)
    (placement : SailPlacement start scope)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (relate : StateAgrees m s) :
    ∃ final, SailRun env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction call generalizing m with
  | nil => exact ⟨m, .nil _ _ _, relate, fun _ _ => rfl⟩
  | @segment tick s mid out head rest image places front back ih =>
    have scheduleCode : ScheduledCode env image.bytes (image.addr start) s := by
      refine ⟨places.image image, ⟨placement.code image, places.exec image, image.verified.packed⟩,
        fun i hi => placement.held.held image i (by omega), ?_⟩
      intro pos cpu ready
      have cells (i : Nat) (inside : i < byteLength image.bytes + 2) :=
        env.preserves pos cpu _ (placement.held.held image i inside)
      exact (canExec_cells_eq _ _ _ _ cells).symm.trans ready
    obtain ⟨midMachine, first, agreesMid, systemMid⟩ := front.to_sail image.verified scheduleCode placement.data
      (fun e he => rights e (List.mem_append_left _ he)) board relate
    obtain ⟨final, tail, agree, system⟩ := ih (fun e he => rights e (List.mem_append_right _ he))
      (board.of_system systemMid) agreesMid
    exact ⟨final, sail_append first tail, agree, systemMid.trans system⟩

end Crypto.BlsFp6MulVStandard.RISCV64

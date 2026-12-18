import Proofs.BlsMiller.RISCVLinked
import Proofs.ModularAdd.RISCVSail

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsMiller.RISCV64

variable {adding : Bool}

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Scheduled SailRun)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.RISCV64.SailPort

private theorem replay_frame {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {events : List (List Access)} {scope : BorrowScope} (segment : Replay bytes base s events t)
    (authority : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction segment with
  | nil => exact ⟨authority,fun _ _ => rfl⟩
  | @step s _ op _ _ allowed _ ih =>
    obtain ⟨kept, frame⟩ := ih (authority.preserved (op.permissions s))
    refine ⟨kept, fun p outside => (frame p outside).trans ?_⟩
    apply op.protected_cell s p allowed
    cases h : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · exact False.elim (outside (authority.write p h))

theorem Path.frame {start s t : CPU} {events : List (List Access)} {scope : BorrowScope}
    (walk : Path adding start s events t) (authority : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction walk with
  | nil => exact ⟨authority,fun _ _ => rfl⟩
  | segment _ head _ ih =>
    obtain ⟨mid, before⟩ := replay_frame head authority
    obtain ⟨after, last⟩ := ih mid
    exact ⟨after,fun p outside => (last p outside).trans (before p outside)⟩

structure HoldsImage (adding : Bool) (start : CPU) (scope : BorrowScope) : Prop where
  held : ∀ (image : Image adding) (i : Nat), i < byteLength image.bytes + 2 →
    scope.protected (image.addr start + BitVec.ofNat 64 i)

inductive ScheduledPath (adding : Bool) (start : CPU) {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : ScheduledPath adding start env tick s [] s
  | segment {tick : Nat} {s mid out : CPU} {head rest : List (List Access)} (image : Image adding)
      (places : Placed adding start s)
      (front : Scheduled image.bytes (image.addr start) env tick s head mid)
      (tail : ScheduledPath adding start env (tick + head.length) mid rest out) :
      ScheduledPath adding start env tick s (head ++ rest) out

private theorem Replay.preserve_scope {bytes : List (Array UInt8)} {base : Addr}
    {s t : CPU} {events : List (List Access)} (segment : Replay bytes base s events t)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem := by
  induction segment with
  | nil => exact permissions
  | @step s _ op _ _ _ _ ih => exact ih (permissions.preserved (op.permissions s))

theorem Path.borrowed_accesses {start s t : CPU} {events : List (List Access)} (path : Path adding start s events t)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | segment image head _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with before | after
    · exact head.borrowed_accesses permissions e before
    · exact ih (Replay.preserve_scope head permissions) e after

private theorem Placed.of_agreement {start s t : CPU} (mapping : Placed adding start s)
    {scope : BorrowScope} (holds : HoldsImage adding start scope)
    (agreement : BorrowAgreement scope.protected s t) : Placed adding start t := by
  refine ⟨?_, ?_, mapping.even⟩
  · intro image i hi
    have held := holds.held image i (by omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (agreement.memory _ held).symm)).trans
      (mapping.image image i hi)
  · intro image
    have shared (i : Nat) (hi : i < byteLength image.bytes + 2) :=
      agreement.memory _ (holds.held image i hi)
    exact (canExec_cells_eq _ _ _ _ shared).symm.trans (mapping.exec image)

set_option maxRecDepth 10000 in
theorem Path.scheduled {start s t u : CPU} {events : List (List Access)} (path : Path adding start s events t)
    {scope : BorrowScope} (env : MemorySchedule scope.protected) (tick : Nat)
    (places : Placed adding start s) (held : HoldsImage adding start scope) (agreement : BorrowAgreement scope.protected s u)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) :
    ∃ out, ScheduledPath adding start env tick u events out ∧ BorrowAgreement scope.protected t out := by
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
    {tick : Nat} {m n k : Crypto.RISCV64.SailPort.Machine} {s t u : CPU} {x y : List (List Access)}
    (one : SailRun env tick m s x n t)
    (two : SailRun env (tick + x.length) n t y k u) :
    SailRun env tick m s (x ++ y) k u := by
  induction one with
  | nil => exact two
  | @cons tick m next final s out op ast events decoded projection executed _ ih =>
    have rest : SailRun env (tick + 1 + events.length) final out y k u := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm events.length 1] using two
    exact .cons decoded projection executed (ih rest)

structure SailPlacement (adding : Bool) (start : CPU) (scope : BorrowScope) where
  held : HoldsImage adding start scope
  code : ∀ image : Image adding, RAMWindow (image.addr start) (byteLength image.bytes + 2)
  data : ∀ p, scope.protected p → RAMWindow p 1

set_option maxRecDepth 10000 in
theorem ScheduledPath.to_sail {start s out : CPU} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {events : List (List Access)} (call : ScheduledPath adding start env tick s events out)
    (placement : SailPlacement adding start scope)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Crypto.RISCV64.SailPort.Machine} (board : ScalarBoard m) (relate : StateAgrees m s) :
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

#print axioms Path.frame
#print axioms Path.borrowed_accesses
#print axioms Path.scheduled
#print axioms ScheduledPath.to_sail

end Crypto.BlsMiller.RISCV64

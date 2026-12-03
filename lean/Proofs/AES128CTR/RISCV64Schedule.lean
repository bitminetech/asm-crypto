import Proofs.AES128CTR.RISCV64Linked
import Proofs.HMACSHA256.RISCV64Scheduling

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Keccak256 (byteLength)

def codeBytes (base : BitVec 64) (p : BitVec 64) : Prop :=
  ∃ (r : CtrRoutine) (i : Nat), i < byteLength r.bytes + 2 ∧ p = r.address base + BitVec.ofNat 64 i

structure CtrEnvironment (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess scope (event tick s)

theorem CtrNativeRun.scheduled_borrowed {base : BitVec 64} {s out : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events out) {scope : BorrowScope}
    (permissions : ScopedPermissions scope s.mem) (env : CtrEnvironment scope)
    (code : ∀ p, codeBytes base p → scope.protected p) :
    ∃ result, CtrScheduledRun base env.schedule 0 s events result ∧ BorrowAgreement scope.protected out result ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have allowed := run.borrowed_accesses permissions
  obtain ⟨actual, executed, agrees⟩ := run.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e present a found => within_scope (allowed e present a found))
    (fun r i fit => code _ ⟨r, i, by omega, rfl⟩)
  exact ⟨actual, executed, agrees, allowed⟩

/-- The target timing assumptions equip each admitted instruction with a cost
that depends only on its architectural fetch and data accesses. -/
structure TimingProfile where
  cost : Op → CPU → Nat
  publicCost : List Access → Nat
  law : ∀ op s, cost op s = publicCost (op.accesses s)

def instructionUnits : TimingProfile := ⟨fun _ _ => 1, fun _ => 1, fun _ _ => rfl⟩

def TimingProfile.traceCost (profile : TimingProfile) (events : List (List Access)) : Nat :=
  (events.map profile.publicCost).sum

inductive CtrCostedRun (base : BitVec 64) (profile : TimingProfile) {P : BitVec 64 → Prop}
    (schedule : MemorySchedule P) : Nat → CPU → List (List Access) → CPU → Nat → Prop where
  | nil (tick : Nat) (s : CPU) : CtrCostedRun base profile schedule tick s [] s 0
  | step {tick : Nat} {s t : CPU} {r : CtrRoutine} {op : Op} {events : List (List Access)} {cost : Nat}
      (fetched : r.fetch base (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all
        (Access.permitted (schedule.advance tick s)) = true)
      (tail : CtrCostedRun base profile schedule (tick + 1) (op.step (s.write (schedule.advance tick s))) events t cost) :
      CtrCostedRun base profile schedule tick s (op.accesses (s.write (schedule.advance tick s)) :: events) t
        (profile.cost op (s.write (schedule.advance tick s)) + cost)

theorem CtrScheduledRun.costed {base : BitVec 64} {P : BitVec 64 → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)} (run : CtrScheduledRun base env tick s events out)
    (profile : TimingProfile) : CtrCostedRun base profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step fetched grants _ tail =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law]
    exact .step fetched grants tail

theorem CtrCostedRun.erase {base : BitVec 64} {P : BitVec 64 → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)} {profile cost}
    (run : CtrCostedRun base profile env tick s events out cost) : CtrScheduledRun base env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step fetched grants _ tail => exact .step fetched grants tail

end Crypto.AES128CTR.RISCV64

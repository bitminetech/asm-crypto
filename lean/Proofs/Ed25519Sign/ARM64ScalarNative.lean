import Proofs.Ed25519Sign.ARM64ScalarAdmission
import Proofs.Ed25519Sign.ARM64LinkedStage

namespace Crypto.Ed25519.Sign.ARM64.Scalar

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Poly1305.ARM64 (ScheduledExecution)
open Crypto.Ed25519.PointEncode.ARM64 (WritesInside operation_frame)

private theorem liftScalar {image : Program} {parent child : BorrowScope}
    (inside : ∀ p, child.protected p → parent.protected p)
    (exclusive : ∀ p, child.exclusive p → parent.exclusive p)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat)
    {step before events after}
    (run : ScheduledExecution image (childEnvironment inside exclusive env tick) step before events after)
    (rights : ∀ e ∈ events, CallAccess child (observedAccessEvent e)) :
    (∀ fpcr, Schedule env (tick + step) ⟨before, fpcr⟩ events ⟨after, fpcr⟩) ∧
    ∀ p, parent.protected p → ¬child.exclusive p → after.mem.cells p = before.mem.cells p := by
  induction run with
  | nil => exact ⟨fun _ => .done _ _, fun _ _ _ => rfl⟩
  | @step now s out op rest allowed live fetched globals safe tail ih =>
    let ready := env.advance (tick + now) s
    have owned := rights _ List.mem_cons_self
    obtain ⟨next, keeps⟩ := ih (fun e h => rights e (List.mem_cons_of_mem _ h))
    refine ⟨?_, ?_⟩
    · intro fpcr
      exact .step (.inl (.localStep allowed)) live fetched globals safe
        (by simpa only [Nat.add_assoc] using next fpcr)
    · intro p parentHeld outside
      have bounded : WritesInside child op ready := by
        intro a present mark i fits
        exact owned.2.1 _ ⟨a, present, mark, i, fits, rfl⟩
      exact (keeps p parentHeld outside).trans
        ((operation_frame child op ready (.localStep allowed) bounded p outside).trans
          (env.cells (tick + now) s trivial p parentHeld).symm)

private theorem liftAccess {parent child : BorrowScope}
    (inside : ∀ p, child.protected p → parent.protected p)
    (exclusive : ∀ p, child.exclusive p → parent.exclusive p)
    {access : AccessEvent} (rights : CallAccess child access) : CallAccess parent access :=
  ⟨fun p h => inside p (rights.1 p h), fun p h => exclusive p (rights.2.1 p h), rights.2.2⟩

namespace ProductNative

open Crypto.Ed25519.ScalarMul.ARM64.Standard (Invocation Result scopeAt specification equal_of_extent)

theorem scheduled {base : Word} (c : Invocation base) {parent : BorrowScope}
    (inside : ∀ p, (scopeAt base c.cpu).protected p → parent.protected p)
    (exclusive : ∀ p, (scopeAt base c.cpu).exclusive p → parent.exclusive p)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) :
    ∃ out events, (∀ fpcr, Schedule env tick ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
      events.length ≤ 224 ∧ Result c out ∧
      (∀ p, parent.protected p → ¬(scopeAt base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ events, CallAccess parent (observedAccessEvent e) := by
  have complete : specification.Complete := equal_of_extent.referenceAndSafety
  obtain ⟨out, events, path, bound, result, access⟩ := complete c (childEnvironment inside exclusive env tick)
  have rights (e) (seen : e ∈ events) : CallAccess (scopeAt base c.cpu) (observedAccessEvent e) :=
    access e seen _ (List.mem_singleton_self _)
  obtain ⟨schedule, frame⟩ := liftScalar inside exclusive env tick path rights
  exact ⟨out, events, by simpa only [Nat.add_zero] using schedule, bound, result, frame,
    fun e h => liftAccess inside exclusive (rights e h)⟩

end ProductNative

namespace AdditionNative

open Crypto.Ed25519.ScalarAdd.ARM64.Standard (Invocation Result scopeAt specification equal_of_extent)

theorem scheduled {base : Word} (c : Invocation 136 base) {parent : BorrowScope}
    (inside : ∀ p, (scopeAt 136 base c.cpu).protected p → parent.protected p)
    (exclusive : ∀ p, (scopeAt 136 base c.cpu).exclusive p → parent.exclusive p)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) :
    ∃ out events, (∀ fpcr, Schedule env tick ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
      events.length ≤ 24 ∧ Result c out ∧
      (∀ p, parent.protected p → ¬(scopeAt 136 base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ events, CallAccess parent (observedAccessEvent e) := by
  have complete : (specification 136).Complete := (equal_of_extent 136).referenceAndSafety
  obtain ⟨out, events, path, bound, result, access⟩ := complete c (childEnvironment inside exclusive env tick)
  have rights (e) (seen : e ∈ events) : CallAccess (scopeAt 136 base c.cpu) (observedAccessEvent e) :=
    access e seen _ (List.mem_singleton_self _)
  obtain ⟨schedule, frame⟩ := liftScalar inside exclusive env tick path rights
  exact ⟨out, events, by simpa only [Nat.add_zero] using schedule, bound, result, frame,
    fun e h => liftAccess inside exclusive (rights e h)⟩

end AdditionNative

#print axioms ProductNative.scheduled
#print axioms AdditionNative.scheduled

end Crypto.Ed25519.Sign.ARM64.Scalar

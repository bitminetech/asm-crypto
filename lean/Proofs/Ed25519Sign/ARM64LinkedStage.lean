import Proofs.Ed25519Sign.ARM64Schedule
import Proofs.Ed25519PointEncode.ARM64NativeFrame

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PointEncode.ARM64 (WritesInside operation_frame)

theorem liftLinked {I : Type} {imageAt : I → Program} {parent child : BorrowScope}
    (inside : ∀ p, child.protected p → parent.protected p)
    (exclusive : ∀ p, child.exclusive p → parent.exclusive p)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) {step before events after}
    (run : LinkedSchedule imageAt (childEnvironment inside exclusive env tick) step before events after) :
    LinkedSchedule imageAt env (tick + step) before events after := by
  induction run with
  | nil => exact .nil _ _
  | step form running decoded fetched globals safe _ ih =>
    exact .step form running decoded fetched globals safe (by simpa only [Nat.add_assoc] using ih)

theorem linkedKeepsCell {I : Type} {imageAt : I → Program} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick start events exit}
    (run : LinkedSchedule imageAt env tick start events exit) (writeRegion : BitVec 64 → Prop)
    (writes : ∀ e ∈ events, ∀ p, (observedAccessEvent e).writes p → writeRegion p)
    (p : BitVec 64) (held : scope.protected p) (outside : ¬writeRegion p) :
    exit.mem.cells p = start.mem.cells p := by
  induction run with
  | nil => rfl
  | @step now s out op kind tail form _ _ _ _ _ _ ih =>
    let ready := env.advance now s
    let footprint : BorrowScope := ⟨fun _ => False, writeRegion⟩
    have bounded : WritesInside footprint op ready := by
      intro a present mark i fits
      exact writes _ List.mem_cons_self _ ⟨a, present, mark, i, fits, rfl⟩
    have localCell : (execute op ready).mem.cells p = ready.mem.cells p := by
      cases form with
      | localStep permitted => exact operation_frame footprint op ready (.localStep permitted) bounded p outside
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    exact (ih (fun e present => writes e (List.mem_cons_of_mem _ present))).trans
      (localCell.trans (env.cells now s trivial p held).symm)

#print axioms liftLinked
#print axioms linkedKeepsCell

end Crypto.Ed25519.Sign.ARM64

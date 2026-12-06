import Proofs.Ed25519PublicKey.RISCV64BorrowedSelect
import Proofs.Ed25519PublicKey.RISCV64PointCoreSail
import Proofs.Ed25519PublicKey.RISCV64PointCoreFrame
import Proofs.Ed25519PublicKey.RISCV64PointMulControlSail
import Proofs.Ed25519PublicKey.RISCV64PointMaskSail
import Proofs.Ed25519PublicKey.RISCV64PointInitSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)

def mulDoubled (s : CPU) := pointReturned .doubling (doubleEntry s)
def mulAdded (s : CPU) := pointReturned .addition (addEntry (mulDoubled s))
def mulMasked (s : CPU) := maskRun (mulAdded s)
def mulSelected (s : CPU) := selectLoop (mulMasked s) 16
def mulIteration (s : CPU) := afterScalarLatch (mulSelected s)

def mulLoop (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => mulIteration (mulLoop s n)

structure PointMulIterationPlacement (s : CPU) where
  doubleCall : SegmentAccess pointDoubleCallImage pointDoubleCall s (doubleEntry s)
  doubleInput : PointCoreInput .doubling (doubleEntry s)
  doubling : PointCorePlacement .doubling (doubleEntry s)
  addCall : SegmentAccess pointAddCallImage pointAddCall (mulDoubled s) (addEntry (mulDoubled s))
  addInput : PointCoreInput .addition (addEntry (mulDoubled s))
  addition : PointCorePlacement .addition (addEntry (mulDoubled s))
  mask : PointMaskPlacement (mulAdded s)
  select : PointSelectPlacement (mulMasked s)
  noWrap : ((mulAdded s).reg 2#5).toNat + 128 < 2 ^ 64
  latch : ScalarLatchPlacement (mulSelected s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mulIteration_sail (s : CPU) (place : PointMulIterationPlacement s) : NativePhase s (mulIteration s) := by
  have doubleArg := doubleCall_sail s place.doubleCall
  have doubled : NativePhase (doubleEntry s) (mulDoubled s) :=
    pointCore_sail .doubling _ place.doubleInput place.doubling
  have addArg := addCall_sail (mulDoubled s) place.addCall
  have added : NativePhase (addEntry (mulDoubled s)) (mulAdded s) :=
    pointCore_sail .addition _ place.addInput place.addition
  have mask : NativePhase (mulAdded s) (mulMasked s) := by
    intro m board state
    obtain ⟨ev, out, ran, view, sys, _⟩ := pointMask_sail (mulAdded s) place.mask board state
    exact ⟨ev, out, point_toNativePath ran, view, sys⟩
  have select : NativePhase (mulMasked s) (mulSelected s) := by
    intro m board state
    have maskState := pointMask_effect (mulAdded s)
    have limit : (mulMasked s).reg 28#5 = (mulMasked s).reg 7#5 + 128#64 := by
      rw [show (mulMasked s).reg 7#5 = _ from maskState.start]
      exact maskState.limit
    have wrap : ((mulMasked s).reg 7#5).toNat + 128 < 2 ^ 64 := by
      rw [show (mulMasked s).reg 7#5 = _ from maskState.start]
      exact place.noWrap
    obtain ⟨ev, out, ran, view, sys, _⟩ := selectLoop_sail (mulMasked s) (scalarBit (mulAdded s))
      maskState.mask limit wrap place.select board state
    exact ⟨ev, out, point_toNativePath (frozen_toPointPath ran), view, sys⟩
  exact doubleArg.trans (doubled.trans (addArg.trans (added.trans (mask.trans
    (select.trans (scalarLatch_sail _ place.latch))))))

set_option maxRecDepth 8192 in
theorem mulLoop_sail (s : CPU) (n : Nat)
    (place : ∀ i < n, PointMulIterationPlacement (mulLoop s i)) : NativePhase s (mulLoop s n) := by
  induction n with
  | zero => exact NativePhase.seed (SeedPhase.refl s)
  | succ n ih => exact (ih (fun i hi => place i (by omega))).trans (mulIteration_sail _ (place n (by omega)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulIteration_borrowed (s : CPU) (place : PointMulIterationPlacement s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (mulIteration s) := by
  have doubleArg := doubleCall_borrowed s place.doubleCall rights
  have doubled : BorrowedPhase scope.protected (doubleEntry s) (mulDoubled s) :=
    pointCore_borrowed .doubling _ place.doubling (rights.preserved doubleArg.permissions)
  have first := doubleArg.trans doubled
  have addArg := addCall_borrowed (mulDoubled s) place.addCall (rights.preserved first.permissions)
  have entered := first.trans addArg
  have added : BorrowedPhase scope.protected (addEntry (mulDoubled s)) (mulAdded s) :=
    pointCore_borrowed .addition _ place.addition (rights.preserved entered.permissions)
  have masks := entered.trans added
  have mask : BorrowedPhase scope.protected (mulAdded s) (mulMasked s) :=
    pointMask_borrowed _ place.mask (rights.preserved masks.permissions)
  have masked := masks.trans mask
  have maskState := pointMask_effect (mulAdded s)
  have limit : (mulMasked s).reg 28#5 = (mulMasked s).reg 7#5 + 128#64 := by
    rw [show (mulMasked s).reg 7#5 = _ from maskState.start]
    exact maskState.limit
  have wrap : ((mulMasked s).reg 7#5).toNat + 128 < 2 ^ 64 := by
    rw [show (mulMasked s).reg 7#5 = _ from maskState.start]
    exact place.noWrap
  have selectRights := rights.preserved masked.permissions
  have code (j : Nat) (bound : j < Crypto.Keccak256.byteLength pointSelectImage + 2) :
      scope.protected ((mulMasked s).pc + BitVec.ofNat 64 j) := by
    have executable := (place.select.iterate ⟨0, by decide⟩).placement.executable
    exact selectRights.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp executable j bound)
  have select : BorrowedPhase scope.protected (mulMasked s) (mulSelected s) :=
    ⟨_, selectLoop_borrowedPublic (scalarBit (mulAdded s)) maskState.mask limit wrap place.select code selectRights⟩
  have selected := masked.trans select
  exact selected.trans (scalarLatch_borrowed _ place.latch (rights.preserved selected.permissions))

set_option maxRecDepth 8192 in
theorem mulLoop_borrowed (s : CPU) (n : Nat) (place : ∀ i < n, PointMulIterationPlacement (mulLoop s i))
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (mulLoop s n) := by
  induction n with
  | zero => exact ⟨[], .nil _⟩
  | succ n ih =>
    have front := ih (fun i hi => place i (by omega))
    exact front.trans (mulIteration_borrowed _ (place n (by omega)) (rights.preserved front.permissions))

end Crypto.Ed25519.PublicKey.RISCV64

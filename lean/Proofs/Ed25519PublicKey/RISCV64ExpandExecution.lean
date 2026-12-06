import Proofs.Ed25519PublicKey.RISCV64ExpandSetupSail
import Proofs.Ed25519PublicKey.RISCV64ExpandPruneSail
import Proofs.SHA512Block.RISCV64SeedWrapperSail
import Proofs.SHA512Block.RISCV64SeedWrapperFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (hashSeed)

def expandSeedHashEntry (s : CPU) := expandHashEntry (expandSave s)
def expandAfterHash (s : CPU) := seedWrapperReturned (expandSeedHashEntry s)
def expandReturned (s : CPU) := expandAfterPrune (expandAfterHash s)

structure ExpandInvocation (s : CPU) (seed : Vector UInt8 32) : Prop where
  imageInput : ExpandSeedPlacement (expandSave s) seed
  callInputs : SeedWrapperCallInputs (expandSeedHashEntry s) seed
  shaFrame : WrapperSaved (expandSeedHashEntry s)

structure ExpandPlacement (s : CPU) where
  beforeHash : ExpandSetupPlacement s
  sha : SeedWrapperPlacement (expandSeedHashEntry s)
  afterHash : PrunePlacement (expandAfterHash s)

theorem expandExecution_sail (s : CPU) (seed : Vector UInt8 32)
    (inv : ExpandInvocation s seed) (place : ExpandPlacement s) :
    NativePhase s (expandReturned s) :=
  (NativePhase.seed (expandSetup_sail s place.beforeHash)).trans
    ((NativePhase.seed (seedWrapper_sail _ seed inv.callInputs place.sha)).trans
      (expandPrune_sail _ place.afterHash))

private theorem savedDest (s : CPU) : (expandSave s).reg 10#5 = s.reg 10#5 := by
  have same := (Crypto.Poly1305.RISCV64.caller_enter_execution s 64).1
  have registers : (expandSave s).reg 10#5 =
      (s.put 2#5 (Crypto.Poly1305.RISCV64.reservedStack s 64)).reg 10#5 := by
    unfold CPU.reg
    rw [show (expandSave s).regs = _ from same]
  exact registers.trans (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem expandReturned_scalar (s : CPU) (seed : Vector UInt8 32) (inv : ExpandInvocation s seed) (i : Fin 32) :
    (expandReturned s).mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) =
      (prunedBytes (hashSeed seed))[i.val].toBitVec := by
  let entry := expandSeedHashEntry s
  let after := expandAfterHash s
  have passed : ExpandHashEntryView (expandSave s) entry seed :=
    expandHashEntry_effect (expandSave s) seed inv.imageInput
  have digest := seedWrapper_digest entry seed inv.callInputs
  have frame := seedWrapper_abi entry seed inv.callInputs inv.shaFrame
  have destination : after.reg 8#5 = s.reg 10#5 :=
    (frame.2 ⟨1, by decide⟩).trans (passed.savedDst.trans (savedDest s))
  have entryDst : entry.reg 11#5 = s.reg 10#5 := passed.dest.trans (savedDest s)
  have hash (j : Fin 64) : after.mem.read8 (after.reg 8#5 + BitVec.ofNat 64 j.val) =
      (hashSeed seed)[j.val].toBitVec := by rw [destination, ← entryDst]; exact digest.1 j
  have unchanged : (expandReturned s).mem = (runPrune after).mem :=
    Crypto.Poly1305.RISCV64.caller_return_memory 64 (runPrune after)
  rw [unchanged, ← destination]
  exact runPrune_reference after (hashSeed seed) hash i

set_option maxRecDepth 8192 in
theorem expandExecution_borrowed (s : CPU) (place : ExpandPlacement s) {scope : Crypto.Baseline.BorrowScope}
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem)
    (sha : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope (expandSeedHashEntry s).mem →
      BorrowedPhase scope.protected (expandSeedHashEntry s) (expandAfterHash s)) :
    BorrowedPhase scope.protected s (expandReturned s) := by
  have setup : BorrowedPhase scope.protected s (expandSeedHashEntry s) :=
    expandSetup_borrowed s place.beforeHash rights
  have afterHash := setup.trans (sha (rights.preserved setup.permissions))
  exact afterHash.trans (expandPrune_borrowed _ place.afterHash (rights.preserved afterHash.permissions))

end Crypto.Ed25519.PublicKey.RISCV64

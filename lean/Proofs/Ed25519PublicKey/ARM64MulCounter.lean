import Proofs.Ed25519PublicKey.ARM64PointCallerFrame
import Proofs.Ed25519PublicKey.ARM64MulRoundGeometry
import Proofs.Ed25519PublicKey.ARM64NeutralPoint

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (savedRegister)

theorem doubleCall_keepsCounter (s : Arm64.State) :
    (mulDoubleEntry s).readReg64 .x21 = s.readReg64 .x21 := by
  simp (config := {decide := true}) [mulDoubleEntry, mulDoubleSite, mulDoubleArgs, linkedBranch,
    runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write]

theorem addCall_keepsCounter (s : Arm64.State) :
    (linkedBranch (runDecoded mulAddArgs s) (448#64 - 232#64)).readReg64 .x21 = s.readReg64 .x21 := by
  simp (config := {decide := true}) [mulAddArgs, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem doubledCounter {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    (mulDoubled s).readReg64 .x21 = s.readReg64 .x21 := by
  have target : (mulDoubleEntry s).readReg64 .x0 = (mulDoubleEntry s).sp + parentResultOffset .doubling := by
    obtain ⟨arg, sp⟩ := mulDoubleEntry_geometry s
    rw [arg, sp, parentResultOffset, BitVec.add_zero]
  have restored := pointReturned_registers place.double data.doubleFrame data.doubleCopy
    (by intro impossible; cases impossible) target data.doubleReturn ⟨4, by decide⟩
  exact restored.trans (doubleCall_keepsCounter s)

attribute [local irreducible] mulDoubled

set_option maxRecDepth 8192 in
theorem mulAdded_keepsCounter {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    (mulAdded s).readReg64 .x21 = s.readReg64 .x21 := by
  have target : (mulAddEntry s).readReg64 .x0 = (mulAddEntry s).sp + parentResultOffset .addition := by
    obtain ⟨arg, sp⟩ := mulAddEntry_geometry s
    rw [arg, sp]
    rfl
  have restored := pointReturned_registers place.add data.addFrame data.addCopyLeft
    (fun _ => data.addCopyRight) target data.addReturn ⟨4, by decide⟩
  have passed : (mulAddEntry s).readReg64 .x21 = (mulDoubled s).readReg64 .x21 :=
    addCall_keepsCounter (mulDoubled s)
  exact restored.trans (passed.trans (doubledCounter place data))

attribute [local irreducible] mulAdded mulSelected mulMasked

set_option maxRecDepth 8192 in
theorem mulRound_counter {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s)
    (i : Fin 256) (count : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    (mulRound s).readReg64 .x21 = s.readReg64 .x21 - 1#64 := by
  have added := mulAdded_keepsCounter place data
  have mask := mulMask_effect (mulAdded s) place.scalar
  have selected := selectPrefix_effect (mulMasked s) (scalarSelected (mulAdded s)) place.select 16 (by decide)
  have keptMask : (mulMasked s).readReg64 .x21 = (mulAdded s).readReg64 .x21 := by
    unfold mulMasked
    exact mask.index
  have atEnd : (mulSelected s).readReg64 .x21 = s.readReg64 .x21 := by
    unfold mulSelected
    exact selected.index.trans (keptMask.trans added)
  have latch := mulLatch_effect (mulSelected s) i (atEnd.trans count)
  exact latch.counter.trans (congrArg (· - 1#64) atEnd)

private theorem remaining_step (i : Fin 255) :
    BitVec.ofNat 64 (255 - i.val) - 1#64 = BitVec.ofNat 64 (255 - (i.val + 1)) :=
  (show ∀ j : Fin 255, BitVec.ofNat 64 (255 - j.val) - 1#64 =
    BitVec.ofNat 64 (255 - (j.val + 1)) by decide +kernel) i

private theorem prefix_initCount (s : Arm64.State) : (mulPrefix s 0).readReg64 .x21 = 255#64 :=
  (mulIndex_effect (mulNeutral s)).2.2.1

private theorem prefix_step (s : Arm64.State) (n : Nat) :
    mulPrefix s (n + 1) = mulRound (mulPrefix s n) := rfl

attribute [local irreducible] mulPrefix mulRound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulPrefix_counter {base s} (place : PointMulPlacement base s)
    (data : ∀ i < 256, MulRoundResources (mulPrefix s i)) :
    ∀ n < 256, (mulAdded (mulPrefix s n)).readReg64 .x21 = BitVec.ofNat 64 (255 - n) := by
  have start (n : Nat) (bound : n < 256) :
      (mulPrefix s n).readReg64 .x21 = BitVec.ofNat 64 (255 - n) := by
    induction n with
    | zero => exact prefix_initCount s
    | succ n ih =>
      have fits : n < 256 := by omega
      have previous := ih fits
      have step := mulRound_counter (place.round ⟨n, fits⟩) (data n fits) ⟨255 - n, by omega⟩ previous
      rw [prefix_step, step, previous]
      exact remaining_step ⟨n, by omega⟩
  exact fun n fits => (mulAdded_keepsCounter (place.round ⟨n, fits⟩) (data n fits)).trans (start n fits)

end Crypto.Ed25519.PublicKey.ARM64

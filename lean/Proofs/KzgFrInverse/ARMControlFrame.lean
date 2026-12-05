import Proofs.KzgFrInverse.ARMBitPath

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

structure ControlFrame (before after : State) : Prop where
  pointer : after.readReg64 .x19 = before.readReg64 .x19
  exponent : after.readReg64 .x20 = before.readReg64 .x20
  stack : after.sp = before.sp
  memory : after.mem = before.mem
  status : after.status = before.status

theorem BitSite.frame_for (e : ExponentWords) (site : BitSite) (s : State) (i : Nat) :
    ControlFrame s (execute site.instruction (checkedBitFor e s i)) ∧
      (execute site.instruction (checkedBitFor e s i)).readReg64 .x21 = s.readReg64 .x21 := by
  cases site <;>
    simp only [BitSite.instruction, scanBranch, roundBranch, test_bit_effect] <;>
    split <;>
    simp (config := {decide := true}) [ControlFrame, checkedBitFor, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x19, Reg.x20, Reg.x21]
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem BitSite.frame (site : BitSite) (s : State) (i : Nat) :
    ControlFrame s (execute site.instruction (checkedBit s i)) ∧
      (execute site.instruction (checkedBit s i)).readReg64 .x21 = s.readReg64 .x21 :=
  site.frame_for inverseWords s i

theorem latch_frame (s : State) (back : Word) :
    ControlFrame s (runDecoded [decrement, .bCond .GE (-back)] s) := by
  simp only [runDecoded, execInstWithSvc]
  change ControlFrame s (execute (.bCond .GE (-back)) (execute decrement s))
  have update :
      execute decrement s = ((s.writeReg64 .x21 (s.readReg64 .x21 - 1#64)).setPState
        (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC := by
    change ((s.writeReg64 .x21 (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC = _
    rw [addWithCarry64_sub]
  rw [update]
  let t := ((s.writeReg64 .x21 (s.readReg64 .x21 - 1#64)).setPState
    (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC
  change ControlFrame s (if ConditionHolds .GE t.pstate then t.setPC (t.pc + (-back)) else t.advancePC)
  split <;>
    simp (config := {decide := true}) [t, ControlFrame, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21]
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Crypto.Kzg.FrInverse.ARM64

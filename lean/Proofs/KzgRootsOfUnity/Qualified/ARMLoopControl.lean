import Proofs.KzgRootsOfUnity.Qualified.ARMLinked
import Proofs.KzgRootsOfUnity.Output

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub carry64_sub_ge)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)

def afterCompare (s : State) := runDecoded [compareIndex, branchFinished] s
def afterIteration (s : State) := runDecoded [advanceIndex, loopJump] s

theorem compare_effect (s : State) :
    afterCompare s =
      (s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~s.readReg64 .x20) true).2).setPC
        (s.pc + if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x21).toNat then 32#64 else 8#64) := by
  let flags := (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~s.readReg64 .x20) true).2
  have carry : flags.c = decide ((s.readReg64 .x20).toNat ≤ (s.readReg64 .x21).toNat) :=
    carry64_sub_ge _ _
  have precedes : execute compareIndex s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (Arm64.AddWithCarry64 (s.readReg64 .x21)
        (~~~Arm64.shiftVal .W64 (s.readReg64 .x20) .LSL 0) true).1).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x21)
        (~~~Arm64.shiftVal .W64 (s.readReg64 .x20) .LSL 0) true).2).advancePC = _
    rw [show Arm64.shiftVal .W64 (s.readReg64 .x20) .LSL 0 = s.readReg64 .x20 by simp [Arm64.shiftVal, Arm64.shift64]]
    rfl
  change execute branchFinished (execute compareIndex s) = _
  rw [precedes]
  change (if flags.c then (s.setPState flags).setPC (s.pc + 4#64 + 28#64) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry]
  by_cases done : (s.readReg64 .x20).toNat ≤ (s.readReg64 .x21).toNat <;>
    simp only [done, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl

theorem arguments_effect (s : State) :
    let out := runDecoded loopArguments s
    out.readReg64 .x2 = s.readReg64 .x19 + (s.readReg64 .x21 <<< 5) ∧
      out.readReg64 .x0 = s.readReg64 .x19 + (s.readReg64 .x21 <<< 5) - 32#64 ∧
      out.readReg64 .x1 = s.sp + 32#64 ∧ out.pc = s.pc + 12#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [runDecoded, loopArguments, Arm64.execInstWithSvc,
    Arm64.execAddSubShift, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
    addWithCarry64_add, addWithCarry64_sub,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x19, Reg.x21, BitVec.add_assoc]
  exact addWithCarry64_sub _ 32#64

theorem shift_position {n : Nat} (within : n ≤ 2 ^ 32) :
    (BitVec.ofNat 64 n <<< 5) = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]
  simp only [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 32 * n < 2 ^ 64)]

theorem previous_address {i : Nat} (p : Word) (positive : 0 < i) :
    p + BitVec.ofNat 64 (32 * i) - 32#64 = (element p (i - 1)).base := by
  change p + BitVec.ofNat 64 (32 * i) - 32#64 = p + BitVec.ofNat 64 (32 * (i - 1))
  have same : 32 * i = 32 * (i - 1) + 32 := by omega
  rw [same, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem after_iteration (s : State) :
    afterIteration s = (s.writeReg64 .x21 (s.readReg64 .x21 + 1#64)).setPC (s.pc - 24#64) := by
  simp (config := {decide := true}) [afterIteration, advanceIndex, loopJump, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, State.readReg64, State.readReg,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC, RegFile.read, RegFile.write,
    Reg.x21, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64

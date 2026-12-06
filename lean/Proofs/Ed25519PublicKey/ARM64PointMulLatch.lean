import Proofs.Ed25519PublicKey.ARM64PointMulImages

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub pc_advance)
open Crypto.ChaCha20.ARM64 (execute)

def afterMulLatch (s : Arm64.State) := runDecoded mulLatch s

structure MulLatchView (s out : Arm64.State) (i : Fin 256) : Prop where
  pc : out.pc = (if 0 < i.val then s.pc - 96#64 else s.pc + 8#64)
  counter : out.readReg64 .x21 = s.readReg64 .x21 - 1#64
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  result : out.readReg64 .x19 = s.readReg64 .x19
  sp : out.sp = s.sp
  mem : out.mem = s.mem
  status : out.status = s.status

private theorem stillCounting : ∀ i : Fin 256,
    Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~1#64) true).2 =
      decide (0 < i.val) := by decide +kernel

set_option maxRecDepth 8192 in
theorem mulLatch_effect (s : Arm64.State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    MulLatchView s (afterMulLatch s) i := by
  let step := execute (.addSubImm .W64 .SUBS .x21 .x21 1#12 false) s
  have update : step = ((s.writeReg64 .x21 (s.readReg64 .x21 - 1#64)).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC := by
    unfold step execute
    change ((s.writeReg64 .x21 (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).1).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC = _
    rw [addWithCarry64_sub]
  have condition : Arm64.ConditionHolds .GE step.pstate = decide (0 < i.val) := by
    rw [update]
    change Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2 = _
    rw [counter]
    exact stillCounting i
  have sequence : afterMulLatch s = execute (.bCond .GE (-100#64)) step := rfl
  rw [sequence]
  change MulLatchView s
    (if Arm64.ConditionHolds .GE step.pstate then step.setPC (step.pc + (-100#64)) else step.advancePC) i
  rw [condition]
  by_cases more : 0 < i.val <;>
    constructor <;> simp (config := {decide := true}) [more, update, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.setPState, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.Ed25519.PublicKey.ARM64

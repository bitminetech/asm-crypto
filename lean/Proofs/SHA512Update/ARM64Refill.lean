import Proofs.SHA512Update.ARM64Front
import Proofs.SHA512OneShot.ARM64TailCopyTrace
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.SHA512Update.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub carry64_sub_ge)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (FinalReplay seedCopyTest seedCopyByte)
open Crypto.SHA512OneShot.ARM64 (CopyGrants copyBuffer copyBuffer_data copyPrefix copyPrefix_effect
  seedCopyCode copy_tracePublic_at)
open Crypto.Poly1305.ARM64 (Replay)

def refillSetup : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x10 128#16 0,
    .addSubShift .W64 .SUB .x10 .x10 .x22 .LSL 0,
    .addSubShift .W64 .SUBS .xzr .x21 .x10 .LSL 0,
    .condSelect .W64 .CSEL .x10 .x21 .x10 .CC,
    .addSubImm .W64 .ADD .x11 .x19 72#12 false,
    .addSubShift .W64 .ADD .x11 .x11 .x22 .LSL 0,
    .addSubShift .W64 .ADD .x22 .x22 .x10 .LSL 0,
    .addSubShift .W64 .SUB .x21 .x21 .x10 .LSL 0]

def copyAmount (s : Arm64.State) : Word :=
  let space := 128#64 - s.readReg64 .x22
  if (s.readReg64 .x21).toNat < space.toNat then s.readReg64 .x21 else space

structure RefillResult (s out : Arm64.State) : Prop where
  copy : out.readReg64 .x10 = copyAmount s
  source : out.readReg64 .x20 = s.readReg64 .x20
  dest : out.readReg64 .x11 = s.readReg64 .x19 + 72#64 + s.readReg64 .x22
  context : out.readReg64 .x19 = s.readReg64 .x19
  remaining : out.readReg64 .x21 = s.readReg64 .x21 - copyAmount s
  filled : out.readReg64 .x22 = s.readReg64 .x22 + copyAmount s
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  cursor : out.pc = s.pc + 32#64
  status : out.status = s.status

theorem refill_checked : checkStraightLine program 64 refillSetup = true := by decide +kernel

theorem refill_loop_checked : checkStraightLine program 96 seedCopyTest = true ∧
    checkStraightLine program 100 seedCopyByte = true := by decide +kernel

private theorem unsigned_lower (a b : Word) :
    Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  change (!(Arm64.AddWithCarry64 a (~~~b) true).2.c) = _
  rw [carry64_sub_ge]
  by_cases h : a.toNat < b.toNat <;> simp [h, Nat.not_le.mpr, Nat.le_of_not_gt]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem refill_effect (s : Arm64.State) : RefillResult s (runDecoded refillSetup s) := by
  constructor <;>
    simp (config := {decide := true}) [refillSetup, copyAmount, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.execAddSubShift, Arm64.execMoveWide, Arm64.execCondSelect,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, addWithCarry64_sub, unsigned_lower, BitVec.add_assoc]

theorem refill_replay {base : Word} (s : Arm64.State) (entry : s.pc = base + 64#64)
    (image : (program base).CodeLoaded s.mem) (alive : s.status = .Running) :
    FinalReplay bytes base s (runDecoded refillSetup s) :=
  FinalReplay.fragment refill_checked entry image ((refill_effect s).status.trans alive)

theorem refill_copy_matched {base : Word} {s t : Arm64.State} {n : Nat}
    (a : CopyGrants s n) (b : CopyGrants t n)
    (pcS : s.pc = base + 96#64) (pcT : t.pc = base + 96#64)
    (textS : (program base).CodeLoaded s.mem) (textT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (stack : s.sp = t.sp) (source : s.readReg64 .x20 = t.readReg64 .x20)
    (dest : s.readReg64 .x11 = t.readReg64 .x11) :
    ∃ events, Replay (program base) s (seedCopyCode n ++ seedCopyTest) events (copyBuffer s n) ∧
      Replay (program base) t (seedCopyCode n ++ seedCopyTest) events (copyBuffer t n) :=
  copy_tracePublic_at refill_loop_checked.1 refill_loop_checked.2 n a b pcS pcT
    textS textT liveS liveT stack source dest

def refillGate : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .xzr .x22 128#12 false, .bCond .CC 88#64]

theorem refill_gate_checked : checkStraightLine program 116 refillGate = true := by decide +kernel

theorem refill_gate_effect (s : Arm64.State) :
    let out := runDecoded refillGate s
    out.pc = s.pc + (if (s.readReg64 .x22).toNat < 128 then 92#64 else 8#64) ∧
      out.regs = s.regs ∧ out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status := by
  have low := unsigned_lower (s.regs.regs 22#5) 128#64
  change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (s.regs.regs 22#5)
    18446744073709551487#64 true).2 = _ at low
  by_cases small : (s.regs.regs 22#5).toNat < 128 <;>
    simp (config := {decide := true}) [refillGate, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, low, small]

end Crypto.SHA512Update.ARM64

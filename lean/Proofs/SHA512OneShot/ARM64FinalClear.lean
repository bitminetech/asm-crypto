import Proofs.SHA512OneShot.ARM64FinalizeControl
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.SHA512Block.ARM64 (seedFinalProgram)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)

def extraBlockCall : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0, .logicalShift .W64 .ORR .x1 .xzr .x21 .LSL 0,
    .moveWide .W64 .MOVZ .x2 1#16 0, .bl 136#64]

def clearIndex : List Arm64.Instr := [.moveWide .W64 .MOVZ .x10 0#16 0]
def clearWord : List Arm64.Instr :=
  [.str .X64 .xzr (.RegOffset .x21 .x10 .UXTX 0), .addSubImm .W64 .ADD .x10 .x10 8#12 false,
    .addSubImm .W64 .SUBS .xzr .x10 112#12 false, .bCond .CC (-12#64)]

set_option maxRecDepth 8192 in
theorem clear_decodes : [92, 96, 100, 104].mapM (decodeAt seedFinalProgram) = some extraBlockCall ∧
    checkStraightLine seedFinalProgram 108 clearIndex = true ∧
    checkStraightLine seedFinalProgram 112 clearWord = true := by decide +kernel

structure ClearWordView (s out : Arm64.State) (i : Fin 14) : Prop where
  memory : out.mem = s.mem.write64 (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 0#64
  cursor : out.pc = s.pc + (if i.val + 1 = 14 then 16#64 else 0#64)
  index : out.readReg64 .x10 = BitVec.ofNat 64 (8 * (i.val + 1))
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  status : out.status = s.status

set_option maxHeartbeats 3500000 in
theorem clearWord_effect (s : Arm64.State) (i : Fin 14)
    (index : s.readReg64 .x10 = BitVec.ofNat 64 (8 * i.val))
    (grant : s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ClearWordView s (runDecoded clearWord s) i := by
  have bound : ∀ k : Fin 14, Arm64.ConditionHolds .CC
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 (8 * (k.val + 1))) 18446744073709551503#64 true).2 =
        decide (k.val + 1 < 14) := by decide +kernel
  have branch := bound i
  have curr : s.regs.regs 10#5 = BitVec.ofNat 64 (8 * i.val) := index
  have write : s.mem.canWrite (s.regs.regs 21#5 + BitVec.ofNat 64 (8 * i.val)) 8 = true := grant
  have succ : BitVec.ofNat 64 (8 * i.val) + 8#64 = BitVec.ofNat 64 (8 * (i.val + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  by_cases last : i.val + 1 = 14 <;>
    constructor <;> simp (config := {decide := true}) [clearWord, runDecoded, Arm64.execInstWithSvc,
      Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.extendVal,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setMem, Arm64.State.setPC, Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.writeSized, curr, write, addWithCarry64_add, succ, branch, last,
      show (i.val + 1 < 14) ↔ i.val + 1 ≠ 14 by have := i.isLt; omega, BitVec.add_assoc]

def clearPrefix (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runDecoded clearWord (clearPrefix s n)

structure ClearEffect (s out : Arm64.State) (n : Nat) : Prop where
  memory : out.mem = writeWords s.mem (s.readReg64 .x21) (fun _ => 0#64) n
  cursor : out.pc = s.pc + (if n = 14 then 16#64 else 0#64)
  index : out.readReg64 .x10 = BitVec.ofNat 64 (8 * n)
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  status : out.status = s.status

theorem clearPrefix_effect (s : Arm64.State) (index : s.readReg64 .x10 = 0#64)
    (grants : ∀ i : Fin 14, s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (bound : n ≤ 14) : ClearEffect s (clearPrefix s n) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [clearPrefix], index, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let prev := clearPrefix s n
    have head := ih (by omega)
    let i : Fin 14 := ⟨n, by omega⟩
    have grant : prev.mem.canWrite (prev.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [show prev.mem = _ from head.memory, show prev.readReg64 .x21 = _ from head.buffer, writeWords_canWrite]
      exact grants i
    have step := clearWord_effect prev i head.index grant
    change ClearEffect s (runDecoded clearWord prev) (n + 1)
    refine ⟨?_, ?_, step.index, step.context.trans head.context, step.buffer.trans head.buffer,
      step.output.trans head.output, step.stack.trans head.stack, step.status.trans head.status⟩
    · rw [step.memory, show prev.mem = _ from head.memory, show prev.readReg64 .x21 = _ from head.buffer]
      rfl
    · rw [step.cursor, show prev.pc = _ from head.cursor, if_neg (by omega : n ≠ 14), BitVec.add_zero]

end Crypto.SHA512OneShot.ARM64

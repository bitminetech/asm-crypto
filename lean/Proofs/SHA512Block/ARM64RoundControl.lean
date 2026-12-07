import Models.SHA512BlocksImage
import Proofs.SHA512Block.ARM64EightRounds

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub)
open Crypto.Reference.SHA512Block (State)

def groupLatch : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x15 .x15 1#12 false, .bCond .NE (-708#64)]

def groupLatchImage := (Crypto.SHA512Blocks.Image.ARM64.drop 210).take 2

theorem groupLatch_decodes :
    Crypto.Poly1305.ARM64.checkStraightLine (Crypto.Poly1305.ARM64.routineImage groupLatchImage) 0 groupLatch = true := by
  decide +kernel

private theorem countCondition : ∀ n : Fin 10,
    Arm64.ConditionHolds .NE ((Arm64.AddWithCarry64
      (BitVec.ofNat 64 (10 - n.val)) (~~~1#64) true).2) = decide (n.val + 1 < 10) := by
  decide +kernel

private theorem counterNext : ∀ n : Fin 10,
    BitVec.ofNat 64 (10 - n.val) - 1#64 = BitVec.ofNat 64 (10 - (n.val + 1)) := by
  decide +kernel

def groupLatchState (s : Arm64.State) (n : Fin 10) : Arm64.State :=
  let arithmetic := Arm64.AddWithCarry64 (s.readReg64 .x15) (~~~1#64) true
  let out := (s.writeReg64 .x15 (BitVec.ofNat 64 (10 - (n.val + 1)))).setPState arithmetic.2
  out.setPC (s.pc + if n.val + 1 < 10 then -704#64 else 8#64)

private theorem counterInsn (s : Arm64.State) (n : Fin 10)
    (index : s.readReg64 .x15 = BitVec.ofNat 64 (10 - n.val)) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUBS .x15 .x15 1#12 false) s =
      let arithmetic := Arm64.AddWithCarry64 (s.readReg64 .x15) (~~~1#64) true
      ((s.writeReg64 .x15 (BitVec.ofNat 64 (10 - (n.val + 1)))).setPState arithmetic.2).advancePC := by
  let arithmetic := Arm64.AddWithCarry64 (s.readReg64 .x15) (~~~1#64) true
  change ((s.writeReg64 .x15 arithmetic.1).setPState arithmetic.2).advancePC = _
  have next : arithmetic.1 = BitVec.ofNat 64 (10 - (n.val + 1)) := by
    rw [show arithmetic.1 = s.readReg64 .x15 - 1#64 from addWithCarry64_sub _ _, index]
    exact counterNext n
  rw [next]

theorem groupLatch_effect (s : Arm64.State) (n : Fin 10)
    (index : s.readReg64 .x15 = BitVec.ofNat 64 (10 - n.val)) :
    runDecoded groupLatch s = groupLatchState s n := by
  simp only [groupLatch, runDecoded, counterInsn s n index]
  have condition : Arm64.ConditionHolds .NE
      (Arm64.AddWithCarry64 (s.readReg64 .x15) (~~~1#64) true).2 = decide (n.val + 1 < 10) := by
    rw [index]
    exact countCondition n
  change Arm64.ConditionHolds .NE
    (Arm64.AddWithCarry64 (s.readReg64 .x15) 18446744073709551614#64 true).2 =
      decide (n.val + 1 < 10) at condition
  by_cases remaining : n.val + 1 < 10 <;>
    simp [Arm64.execInstWithSvc, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState,
      groupLatchState, condition, remaining, BitVec.add_assoc]

structure GroupProgress (s out : Arm64.State) (n : Fin 10) : Prop where
  state : workingState out = eightRoundRef s (workingState s) 8
  pc : out.pc = s.pc + if n.val + 1 < 10 then 0#64 else 712#64
  table : out.readReg64 .x3 = s.readReg64 .x3 + 64#64
  schedule : out.readReg64 .x4 = s.readReg64 .x4 + 64#64
  context : out.readReg64 .x0 = s.readReg64 .x0
  source : out.readReg64 .x1 = s.readReg64 .x1
  blocks : out.readReg64 .x2 = s.readReg64 .x2
  counter : out.readReg64 .x15 = BitVec.ofNat 64 (10 - (n.val + 1))
  memory : out.mem = s.mem
  status : out.status = s.status
  stack : out.sp = s.sp

def runRoundGroup (s : Arm64.State) := runDecoded groupLatch (eightRoundRun s 8)

attribute [local irreducible] eightRoundRun runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem runRoundGroup_effect (s : Arm64.State) (n : Fin 10) (access : GroupReadAccess s)
    (index : s.readReg64 .x15 = BitVec.ofNat 64 (10 - n.val)) :
    GroupProgress s (runRoundGroup s) n := by
  let mid := eightRoundRun s 8
  have result := eightRoundRun_effect s access 8 (by decide)
  have encoded := groupLatch_effect mid n (result.2.counter.trans index)
  unfold runRoundGroup
  rw [encoded]
  have frame := result.2
  have requested : workingState mid = eightRoundRef s (workingState s) 8 := result.1
  constructor
  · rw [← requested]
    simp (config := {decide := true}) [groupLatchState, workingState, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC, Arm64.State.setPState]
  · have pc : mid.pc = s.pc + 704#64 := frame.pc
    change mid.pc + _ = _
    rw [pc, BitVec.add_assoc]
    split <;> rfl
  · exact frame.constants
  · exact frame.schedule
  · exact frame.hash
  · exact frame.source
  · exact frame.blocks
  · simp (config := {decide := true}) [groupLatchState, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC, Arm64.State.setPState]
  · exact frame.memory
  · exact frame.status
  · exact frame.stack

end Crypto.SHA512Block.ARM64

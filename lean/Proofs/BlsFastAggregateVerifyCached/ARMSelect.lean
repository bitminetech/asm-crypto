import Proofs.BlsFastAggregateVerifyCached.ARMGate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsFastAggregateVerifyCached.Image
open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

private def keep (d a : Reg) : Instr := .logicalShift .W64 .ORR d .xzr a .LSL 0

def choose : List Instr :=
  [keep .x19 .x0,keep .x21 .x2,keep .x22 .x3,keep .x23 .x4,
   .addSubImm .W64 .ADD .x24 .x5 8 false,keep .x25 .x6,
   .str .X64 .xzr (.Offset .x25 0),.ldp .W64 false .x9 .x26 (.Offset .x1 8),
   .cbz .W64 false .x26 576#64]

theorem choose_checked : checkStraightLine (routineImage arm64Instructions) 56 choose = true := by
  decide +kernel

def cleared (s : State) := s.mem.write64 (s.readReg64 .x6) 0
def count (s : State) := (cleared s).read64 (s.readReg64 .x1+16#64)
def offset (s : State) := (cleared s).read64 (s.readReg64 .x1+8#64)
def chosen (s : State) :=
  let a := (s.writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x21 (s.readReg64 .x2)
  let b := (a.writeReg64 .x22 (s.readReg64 .x3)).writeReg64 .x23 (s.readReg64 .x4)
  let c := (b.writeReg64 .x24 (s.readReg64 .x5+8#64)).writeReg64 .x25 (s.readReg64 .x6)
  let d := ((c.setMem (cleared s)).writeReg64 .x9 (offset s)).writeReg64 .x26 (count s)
  d.setPC (s.pc + if count s = 0 then 608#64 else 36#64)

structure ChooseAccess (s : State) : Prop where
  out : s.mem.canWrite (s.readReg64 .x6) 8 = true
  start : (cleared s).canRead (s.readReg64 .x1+8#64) 8 = true
  size : (cleared s).canRead (s.readReg64 .x1+16#64) 8 = true

theorem choose_effect (s : State) (h : ChooseAccess s) : runDecoded choose s = chosen s := by
  obtain ⟨a,b,c⟩ := h
  simp (config := {decide := true}) [cleared,State.readReg64,Arm64.RegFile.read] at a b c
  simp (config := {decide := true}) [choose,keep,chosen,cleared,offset,count,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.execAddSubImm,
    Arm64.evalAddSub,Arm64.execLdp,Arm64.execStr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,Memory.writeSized,a,b,c,
    Arm64.shiftVal,Arm64.shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    addWithCarry64_add,Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setMem,
    State.setPC,BitVec.add_assoc]
  all_goals split <;> rfl

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
def chooseEvents (s : State) :=
  observations s.pc s.sp (chosen s).pc [[],[],[],[],[],[],[⟨true,s.readReg64 .x6,8⟩],
    [⟨false,s.readReg64 .x1+8#64,8⟩,⟨false,s.readReg64 .x1+16#64,8⟩]]

theorem choose_events (s : State) (h : ChooseAccess s) : decodedEvents choose s = chooseEvents s := by
  unfold chooseEvents
  rw [← choose_effect s h]
  obtain ⟨a,b,c⟩ := h
  simp (config := {decide := true}) [cleared,State.readReg64,Arm64.RegFile.read] at a b c
  simp (config := {decide := true}) [choose,keep,observations,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,Arm64.execLogicalShift,
    Arm64.evalLogical,Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execLdp,Arm64.execStr,
    Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,
    Arm64.MemWidth.bytes,Memory.writeSized,a,b,c,Arm64.shiftVal,Arm64.shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,State.setMem,State.setPC,BitVec.add_assoc]
  all_goals split <;> rfl

#print axioms choose_checked
#print axioms choose_effect
#print axioms choose_events

end Crypto.BlsFastAggregateVerifyCached.ARM64

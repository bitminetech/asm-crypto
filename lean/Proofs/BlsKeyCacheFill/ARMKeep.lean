import Proofs.BlsKeyCacheFill.ARMArgs

import Proofs.BlsKeyCacheFill.Writeback

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyCacheFill.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

structure Steady (s t : State) : Prop where
  stack : t.sp = s.sp
  keys : t.readReg64 .x19 = s.readReg64 .x19
  index : t.readReg64 .x20 = s.readReg64 .x20
  bound : t.readReg64 .x21 = s.readReg64 .x21
  cache : t.readReg64 .x22 = s.readReg64 .x22
  key : t.readReg64 .x23 = s.readReg64 .x23
  entry : t.readReg64 .x24 = s.readReg64 .x24
  live : t.status = s.status

theorem Steady.trans {s t u : State} (a : Steady s t) (b : Steady t u) : Steady s u :=
  ⟨b.stack.trans a.stack,
    b.keys.trans a.keys,
    b.index.trans a.index,
    b.bound.trans a.bound,
    b.cache.trans a.cache,
    b.key.trans a.key,
    b.entry.trans a.entry,
    b.live.trans a.live⟩

theorem branch_effect (s : State) :
    runDecoded branch s = (s.writeReg64 .x9 2#64).setPC
      (s.pc + if s.readReg64 .x0 = 0#64 then 8#64 else 68#64) := by
  rw [store_bytes.1]
  simp (config := {decide := true}) [runDecoded,addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,addWithCarry64_add,BitVec.add_assoc]
  split <;> rfl

theorem tag_effect (s : State) (write : s.mem.canWrite (s.readReg64 .x24) 8 = true) :
    runDecoded storeStatus s =
      (s.setMem (s.mem.write64 (s.readReg64 .x24) (s.readReg64 .x9))).advancePC := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at write
  simp (config := {decide := true}) [storeStatus,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,State.setMem,Memory.writeSized,write,runDecoded,addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,addWithCarry64_add,BitVec.add_assoc]

theorem valid_effect (s : State) :
    runDecoded setValid s = (s.writeReg64 .x9 1#64).advancePC := by
  simp (config := {decide := true}) [setValid,runDecoded,addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,addWithCarry64_add,BitVec.add_assoc]

theorem iterate_effect (s : State) :
    runDecoded iterate s = (s.writeReg64 .x20 (s.readReg64 .x20+1#64)).setPC (s.pc-248#64) := by
  rw [store_bytes.2.2.2]
  simp (config := {decide := true}) [BitVec.sub_eq_add_neg,runDecoded,addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,addWithCarry64_add,BitVec.add_assoc]

theorem key_head (s : State) :
    let t := runDecoded keyHead s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc+8#64 ∧ pairSource t = s.readReg64 .x23 ∧
      pairTarget t = s.readReg64 .x24 + 8#64 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [keyHead,runDecoded,addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,addWithCarry64_add,BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [keyHead,pairSource,pairTarget,runDecoded,addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,addWithCarry64_add,BitVec.add_assoc]

theorem point_head (s : State) :
    let t := runDecoded pointHead s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc+8#64 ∧ pairSource t = s.sp ∧
      pairTarget t = s.readReg64 .x24 + 56#64 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [pointHead,runDecoded,addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,addWithCarry64_add,BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [pointHead,pairSource,pairTarget,runDecoded,addImm,execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,addWithCarry64_add,BitVec.add_assoc]

end Crypto.BlsKeyCacheFill.ARM64

import Proofs.BlsKeyCacheFill.ARMTransfer
import Proofs.BlsKeyCacheFill.Buffers

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Publish

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.ARM64 (copyPair pairSource pairTarget copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)

def pointHead := [addImm .x11 .sp 144,addImm .x12 .x28 56]
def keyHead := [addImm .x11 .x27 0,addImm .x12 .x28 8]
def storeStatus : List Instr := [.str .W64 .x9 (.Offset .x28 0)]
def setValid : List Instr := [.moveWide .W64 .MOVZ .x9 1 0]

def branch : List Instr := [.moveWide .W64 .MOVZ .x9 2 0,.cbz .W64 true .x0 64#64]

structure Steady (s t : State) : Prop where
  stack : t.sp = s.sp
  keys : t.readReg64 .x19 = s.readReg64 .x19
  index : t.readReg64 .x20 = s.readReg64 .x20
  bound : t.readReg64 .x21 = s.readReg64 .x21
  cache : t.readReg64 .x22 = s.readReg64 .x22
  signature : t.readReg64 .x23 = s.readReg64 .x23
  work : t.readReg64 .x24 = s.readReg64 .x24
  live : t.status = s.status
  output : t.readReg64 .x25 = s.readReg64 .x25
  remaining : t.readReg64 .x26 = s.readReg64 .x26
  key : t.readReg64 .x27 = s.readReg64 .x27
  entry : t.readReg64 .x28 = s.readReg64 .x28

theorem Steady.trans {s t u : State} (a : Steady s t) (b : Steady t u) : Steady s u :=
  ⟨b.stack.trans a.stack,
    b.keys.trans a.keys,
    b.index.trans a.index,
    b.bound.trans a.bound,
    b.cache.trans a.cache,
    b.signature.trans a.signature,
    b.work.trans a.work,
    b.live.trans a.live,
    b.output.trans a.output,
    b.remaining.trans a.remaining,
    b.key.trans a.key,
    b.entry.trans a.entry⟩

theorem tag_effect (s : State) (write : s.mem.canWrite (s.readReg64 .x28) 8 = true) :
    runDecoded storeStatus s =
      (s.setMem (s.mem.write64 (s.readReg64 .x28) (s.readReg64 .x9))).advancePC := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at write
  simp (config := {decide := true}) [storeStatus,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,State.setMem,Memory.writeSized,write,runDecoded,execInstWithSvc,
    State.readReg64,RegFile.read,
    State.advancePC]

theorem valid_effect (s : State) :
    runDecoded setValid s = (s.writeReg64 .x9 1#64).advancePC := by
  simp (config := {decide := true}) [setValid,runDecoded,execInstWithSvc,execMoveWide,
    State.writeReg,State.writeReg64,RegFile.write,
    State.advancePC]

theorem key_head (s : State) :
    let t := runDecoded keyHead s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc+8#64 ∧ pairSource t = s.readReg64 .x27 ∧
      pairTarget t = s.readReg64 .x28 + 8#64 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [keyHead,runDecoded,addImm,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,addWithCarry64_add,BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [keyHead,pairSource,pairTarget,runDecoded,addImm,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,addWithCarry64_add,BitVec.add_assoc]

theorem point_head (s : State) :
    let t := runDecoded pointHead s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc+8#64 ∧ pairSource t = s.sp + 144#64 ∧
      pairTarget t = s.readReg64 .x28 + 56#64 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [pointHead,runDecoded,addImm,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,addWithCarry64_add,BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [pointHead,pairSource,pairTarget,runDecoded,addImm,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,addWithCarry64_add,BitVec.add_assoc]

theorem branch_effect (s : State) :
    runDecoded branch s = (s.writeReg64 .x9 2#64).setPC
      (s.pc + if s.readReg64 .x0 = 0#64 then 8#64 else 68#64) := by
  simp (config := {decide := true}) [branch,runDecoded,execInstWithSvc,execMoveWide,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,BitVec.add_assoc]
  split <;> rfl

#print axioms Steady.trans
#print axioms tag_effect
#print axioms valid_effect
#print axioms key_head
#print axioms point_head
#print axioms branch_effect

end Crypto.BlsFastAggregateVerifyCached.ARM64.Publish

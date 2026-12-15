import Proofs.KzgBatchInverse.ARMCache

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open Crypto.ARM64.Imported (addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
open Crypto.ChaCha20.ARM64 (execute)

def scanEvents (pc sp src : Address) : List InstructionObservation :=
  [⟨pc+0#64,pc+4#64,sp,sp,[]⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
   ⟨pc+8#64,pc+12#64,sp,sp,[⟨false,src+0#64,8⟩,⟨false,src+8#64,8⟩]⟩,
   ⟨pc+12#64,pc+16#64,sp,sp,[]⟩,
   ⟨pc+16#64,pc+20#64,sp,sp,[]⟩,
   ⟨pc+20#64,pc+24#64,sp,sp,[⟨false,src+16#64,8⟩,⟨false,src+24#64,8⟩]⟩,
   ⟨pc+24#64,pc+28#64,sp,sp,[]⟩,
   ⟨pc+28#64,pc+32#64,sp,sp,[]⟩]

theorem scan_events (s : State) (source : ReadBlock s.mem (s.readReg64 .x23)) :
    decodedEvents scanCode s = scanEvents s.pc s.sp (s.readReg64 .x23) := by
  have a := source.first
  have b := source.second
  have c := source.third
  have d := source.fourth
  simp (config := {decide := true}) only [State.readReg64, Arm64.Reg.x23, Arm64.RegFile.read,
    BitVec.reduceBEq, if_false, BitVec.add_assoc, BitVec.reduceAdd] at a b c d
  simp (config := {decide := true}) [scanEvents,decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes, scanCode, testPair, addImm, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20,
      Arm64.Reg.x23, combined, addWithCarry64_add, BitVec.add_assoc, BitVec.or_assoc, a, b, c, d]

theorem frontTest_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (src : s.readReg64 .x23 = t.readReg64 .x23)
    (r : ReadBlock s.mem (s.readReg64 .x23)) (q : ReadBlock t.mem (t.readReg64 .x23))
    (val : residue s.mem (s.readReg64 .x23) = residue t.mem (t.readReg64 .x23)) :
    decodedEvents testForward s = decodedEvents testForward t ∧ (decodedEvents testForward s).length ≤ 10 := by
  have l := scan_effect s r
  have b := scan_effect t q
  rw [test_bytes.1,decodedEvents_append,decodedEvents_append,scan_events s r,scan_events t q,src,sp,pc]
  have zz : (tested s).pstate.z = (tested t).pstate.z := by rw [cmp_zero s r,cmp_zero t q,val]
  have eq : (tested s).pc = (tested t).pc := by
    change (scanned s).pc + 4#64 = (scanned t).pc + 4#64
    rw [l.pc,b.pc,pc]
  have stack : (tested s).sp = (tested t).sp := l.stack.trans (sp.trans b.stack.symm)
  have tail : decodedEvents [branchZero] (tested s) = decodedEvents [branchZero] (tested t) := by
    change ([⟨(tested s).pc,(execute branchZero (tested s)).pc,(tested s).sp,
      (execute branchZero (tested s)).sp,[]⟩] : List InstructionObservation) = [⟨(tested t).pc,(execute branchZero (tested t)).pc,
      (tested t).sp,(execute branchZero (tested t)).sp,[]⟩]
    rw [(branch_effect _).1,(branch_effect _).1,zz]
    simp only [State.setPC,eq,stack]
  refine ⟨congrArg _ ?_,by change 10 ≤ 10;decide⟩
  change (⟨(scanned s).pc,(tested s).pc,(scanned s).sp,(tested s).sp,[]⟩ ::
     decodedEvents [branchZero] (tested s)) =
    (⟨(scanned t).pc,(tested t).pc,(scanned t).sp,(tested t).sp,[]⟩ :: decodedEvents [branchZero] (tested t))
  rw [tail,l.pc,b.pc,pc,l.stack,b.stack,sp,eq,stack]

theorem backTest_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (src : s.readReg64 .x23 = t.readReg64 .x23)
    (r : ReadBlock s.mem (s.readReg64 .x23)) (q : ReadBlock t.mem (t.readReg64 .x23))
    (val : residue s.mem (s.readReg64 .x23) = residue t.mem (t.readReg64 .x23)) :
    decodedEvents testBack s = decodedEvents testBack t ∧ (decodedEvents testBack s).length ≤ 10 := by
  have l := scan_effect s r
  have b := scan_effect t q
  rw [test_bytes.2,decodedEvents_append,decodedEvents_append,scan_events s r,scan_events t q,src,sp,pc]
  have zz : (tested s).pstate.z = (tested t).pstate.z := by rw [cmp_zero s r,cmp_zero t q,val]
  have eq : (tested s).pc = (tested t).pc := by
    change (scanned s).pc + 4#64 = (scanned t).pc + 4#64
    rw [l.pc,b.pc,pc]
  have stack : (tested s).sp = (tested t).sp := l.stack.trans (sp.trans b.stack.symm)
  have tail : decodedEvents [branchNonzero] (tested s) = decodedEvents [branchNonzero] (tested t) := by
    change ([⟨(tested s).pc,(execute branchNonzero (tested s)).pc,(tested s).sp,
      (execute branchNonzero (tested s)).sp,[]⟩] : List InstructionObservation) = [⟨(tested t).pc,(execute branchNonzero (tested t)).pc,
      (tested t).sp,(execute branchNonzero (tested t)).sp,[]⟩]
    rw [(branch_effect _).2,(branch_effect _).2,zz]
    simp only [State.setPC,eq,stack]
  refine ⟨congrArg _ ?_,by change 10 ≤ 10;decide⟩
  change (⟨(scanned s).pc,(tested s).pc,(scanned s).sp,(tested s).sp,[]⟩ ::
     decodedEvents [branchNonzero] (tested s)) =
    (⟨(scanned t).pc,(tested t).pc,(scanned t).sp,(tested t).sp,[]⟩ :: decodedEvents [branchNonzero] (tested t))
  rw [tail,l.pc,b.pc,pc,l.stack,b.stack,sp,eq,stack]

end Crypto.Kzg.BatchInverse.ARM64

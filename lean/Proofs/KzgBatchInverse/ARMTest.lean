import Proofs.KzgBatchInverse.ARMLocate
import Proofs.KzgBatchInverse.ARMSetup
import Proofs.KzgBatchInverse.Zero

namespace Crypto.Kzg.BatchInverse.ARM64
open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)
open Crypto.ChaCha20.ARM64 (execute)

def testPair : List Arm64.Instr :=
  [.ldp .W64 false .x10 .x11 (.PostIndex .x12 16#64),
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0]

def scanCode : List Instr :=
  [addImm .x12 .x23 0, .moveWide .W64 .MOVZ .x9 0#16 0] ++ (List.replicate 2 testPair).flatten

def compare : Instr := .addSubImm .W64 .SUBS .xzr .x9 0#12 false


def branchZero : Instr := .bCond .EQ 36
def branchNonzero : Instr := .bCond .NE 20

theorem test_bytes : testForward = scanCode ++ [compare,branchZero] ∧
    testBack = scanCode ++ [compare,branchNonzero] := by decide +kernel

def scanned (s : State) := runDecoded scanCode s

structure ScanFacts (s : State) : Prop where
  reduced : (scanned s).readReg64 .x9 = combined s.mem (s.readReg64 .x23)
  memory : (scanned s).mem = s.mem
  stack : (scanned s).sp = s.sp
  output : (scanned s).readReg64 .x19 = s.readReg64 .x19
  input : (scanned s).readReg64 .x20 = s.readReg64 .x20
  count : (scanned s).readReg64 .x21 = s.readReg64 .x21
  index : (scanned s).readReg64 .x22 = s.readReg64 .x22
  source : (scanned s).readReg64 .x23 = s.readReg64 .x23
  dest : (scanned s).readReg64 .x24 = s.readReg64 .x24
  status : (scanned s).status = s.status
  pc : (scanned s).pc = s.pc + 32#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem scan_effect (s : State) (source : ReadBlock s.mem (s.readReg64 .x23)) : ScanFacts s := by
  have a := source.first
  have b := source.second
  have c := source.third
  have d := source.fourth
  simp (config := {decide := true}) only [State.readReg64, Arm64.Reg.x23, Arm64.RegFile.read,
    BitVec.reduceBEq, if_false, BitVec.add_assoc, BitVec.reduceAdd] at a b c d
  constructor <;>
    simp (config := {decide := true}) [scanned, scanCode, testPair, addImm, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20,
      Arm64.Reg.x23, combined, addWithCarry64_add, BitVec.add_assoc, BitVec.or_assoc, a, b, c, d]

private theorem zero_cmp (w : BitVec 64) :
    (Arm64.evalAddSub .W64 .SUBS w 0).2.map Arm64.PState.z = some (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [Arm64.evalAddSub, Arm64.AddWithCarry64, same]


def tested (s : State) := execute compare (scanned s)

theorem cmp_zero (s : State) (r : ReadBlock s.mem (s.readReg64 .x23)) :
    (tested s).pstate.z = (residue s.mem (s.readReg64 .x23) == 0) := by
  have h := zero_cmp ((scanned s).readReg64 .x9)
  have flag : (tested s).pstate.z = ((scanned s).readReg64 .x9 == 0#64) := Option.some.inj h
  rw [flag,(scan_effect s r).reduced]
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,combined_zero])

theorem branch_effect (s : State) :
    execute branchZero s = s.setPC (s.pc + if s.pstate.z then 36#64 else 4#64) ∧
    execute branchNonzero s = s.setPC (s.pc + if s.pstate.z then 4#64 else 20#64) := by
  cases h : s.pstate.z <;>
    simp [branchZero,branchNonzero,execute,Arm64.execInstWithSvc,Arm64.ConditionHolds,
      h,State.advancePC,State.setPC]

theorem test_effect (s : State) (r : ReadBlock s.mem (s.readReg64 .x23)) :
    runDecoded testForward s = (tested s).setPC ((tested s).pc +
      if residue s.mem (s.readReg64 .x23) = 0 then 36#64 else 4#64) ∧
    runDecoded testBack s = (tested s).setPC ((tested s).pc +
      if residue s.mem (s.readReg64 .x23) = 0 then 4#64 else 20#64) := by
  rw [test_bytes.1,test_bytes.2,run_append,run_append]
  change execute branchZero (tested s) = _ ∧ execute branchNonzero (tested s) = _
  rw [(branch_effect _).1,(branch_effect _).2,cmp_zero s r]
  simp only [beq_iff_eq, and_self]

end Crypto.Kzg.BatchInverse.ARM64

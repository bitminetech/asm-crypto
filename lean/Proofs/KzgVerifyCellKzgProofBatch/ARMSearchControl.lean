import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchOps
import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def cmp : Instr := .addSubShift .W64 .SUBS .xzr .x13 .x9 .LSL 0
def test : List Instr := [cmp, .bCond .CS (124#64 - 4#64)]
private theorem compare (s : State) :
    runDecoded (test) s =
      (s.setPState (AddWithCarry64 (s.readReg64 .x13) (~~~s.readReg64 .x9) true).2).setPC
        (s.pc + if (s.readReg64 .x13).toNat < (s.readReg64 .x9).toNat
          then 8#64 else 124#64) := by
  let flags := (AddWithCarry64 (s.readReg64 .x13) (~~~s.readReg64 .x9) true).2
  have carry : flags.c = decide ((s.readReg64 .x9).toNat ≤ (s.readReg64 .x13).toNat) := carry64_sub_ge _ _
  have compare : execute cmp s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (AddWithCarry64 (s.readReg64 .x13) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x13) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).2).advancePC = _
    rw [show shiftVal .W64 (s.readReg64 .x9) .LSL 0 = s.readReg64 .x9 by simp [shiftVal, shift64]]
    rfl
  change execute (.bCond .CS (124#64 - 4#64)) (execute cmp s) = _
  rw [compare]
  change (if flags.c then (s.setPState flags).setPC (s.pc + 4#64 + (124#64 - 4#64)) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry,BitVec.add_assoc,BitVec.add_comm 4#64 (_ - _),BitVec.sub_add_cancel]
  by_cases h : (s.readReg64 .x13).toNat < (s.readReg64 .x9).toNat
  · rw [if_pos h, decide_eq_false (Nat.not_le.mpr h)]
    rw [BitVec.add_assoc s.pc 4#64 4#64]
    rfl
  · rw [if_neg h, decide_eq_true (Nat.le_of_not_lt h)]
    rfl

def addr (s : State) := s.sp + 96#64
def index (s : State) := s.mem.read64 (addr s)
def count (s : State) := s.mem.read64 (s.sp + 88#64)

def cursor (s : State) := s.readReg64 .x13
def row (s : State) := s.readReg64 .x27
def out (p : Part) (s : State) := runDecoded (ops p) s

theorem test_effect (s : State)
    (aligned : s.spAligned = true)
    (readI : s.mem.canRead (addr s) 8 = true)
    (readN : s.mem.canRead (s.sp + 88#64) 8 = true) :
    let t := out .test s
    t.pc = s.pc + (if (index s).toNat < (count s).toNat then 16#64 else 132#64) ∧
    Arrays.Keep s t ∧ t.mem = s.mem ∧ cursor t = index s ∧ second t = second s ∧ row t = row s := by
  have splitTest : out .test s = runDecoded test (runDecoded [load .x13 96,load .x9 88] s) := by rfl
  simp [State.spAligned] at aligned
  unfold addr at readI
  rw [splitTest,compare]
  simp (config := {decide := true}) [load,row,cursor,second,Arrays.Keep,index,count,addr,runDecoded,
    State.setPState,State.setPC,aligned,readI,readN,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,State.spAligned,BitVec.add_assoc]
  split <;> rfl

#print axioms test_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block

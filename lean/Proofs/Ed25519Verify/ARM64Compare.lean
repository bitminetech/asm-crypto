import Proofs.Ed25519Verify.ARM64Transfers
import Proofs.Ed25519Verify.X86Compare

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open private wordEquality from Proofs.Ed25519Verify.X86Compare

private def pair (r t b : Reg) (n : BitVec 64) := Instr.ldp .W64 false r t (.Offset b n)
private def xorWord (r t : Reg) := Instr.logicalShift .W64 .EOR r r t .LSL 0
private def orWord (r t : Reg) := Instr.logicalShift .W64 .ORR r r t .LSL 0
private def setFlag (r : Reg) := Instr.str .X64 r (.Offset .x22 0)
private def zeroStatus := Instr.moveWide .W64 .MOVZ .x0 0 0

def compareCode : List Instr :=
  [pair .x9 .x10 .sp 0, pair .x11 .x12 .sp 16,
    pair .x14 .x15 .x21 0, pair .x16 .x17 .x21 16,
    xorWord .x9 .x14, xorWord .x10 .x15, xorWord .x11 .x16, xorWord .x12 .x17,
    orWord .x9 .x10, orWord .x11 .x12, orWord .x9 .x11,
    .addSubImm .W64 .SUBS .xzr .x9 0 false,
    .condSelect .W64 .CSINC .x9 .xzr .xzr .NE, setFlag .x9, zeroStatus]

def scalarReject : List Instr := [setFlag .xzr, zeroStatus]

set_option maxRecDepth 12000 in
theorem compare_decodes : checkStraightLine program 312 compareCode = true ∧
    decodeAt program 372 = some (.b 12) ∧ checkStraightLine program 376 scalarReject = true := by
  decide +kernel

def comparisonWord (s : State) :=
  let a := readWords s.mem s.sp
  let b := readWords s.mem (s.readReg64 .x21)
  ((a.low ^^^ b.low) ||| (a.midLow ^^^ b.midLow)) |||
    ((a.midHigh ^^^ b.midHigh) ||| (a.high ^^^ b.high))

theorem comparison_zero (s : State) :
    comparisonWord s = 0#64 ↔ fieldAt s s.sp = fieldAt s (s.readReg64 .x21) := by
  simp only [comparisonWord, fieldAt, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
  rw [← and_assoc]
  exact wordEquality _ _

structure CompareAccess (s : State) : Prop where
  aligned : s.spAligned = true
  encoded : ∀ i : Fin 4, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  signature : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  flag : s.mem.canWrite (s.readReg64 .x22) 8 = true

structure FlagEffect (s out : State) (flag next : BitVec 64) : Prop where
  mem : out.mem = s.mem.write64 (s.readReg64 .x22) flag
  pc : out.pc = s.pc + next
  sp : out.sp = s.sp
  status : out.status = s.status
  code : out.readReg64 .x0 = 0#64

set_option maxRecDepth 15000 in
set_option maxHeartbeats 10000000 in
theorem compare_effect (s : State) (q : CompareAccess s) :
    FlagEffect s (runDecoded compareCode s)
      (if fieldAt s s.sp = fieldAt s (s.readReg64 .x21) then 1#64 else 0#64) 60#64 := by
  have r0 := q.encoded 0
  have r1 := q.encoded 1
  have r2 := q.encoded 2
  have r3 := q.encoded 3
  have k0 := q.signature 0
  have k1 := q.signature 1
  have k2 := q.signature 2
  have k3 := q.signature 3
  have w := q.flag
  have alignment := q.aligned
  unfold State.spAligned at alignment
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read, BitVec.add_assoc]
    at r0 r1 r2 r3 k0 k1 k2 k3 w
  simp only [← comparison_zero]
  have subZero (x : BitVec 64) : (AddWithCarry64 x (~~~0#64) true).2.z = (x == 0#64) := by
    have sum : (AddWithCarry64 x (~~~0#64) true).1 = x := by
      simp [AddWithCarry64]
      bv_omega
    change ((AddWithCarry64 x (~~~0#64) true).1 == 0#64) = _
    rw [sum]
  constructor <;>
    simp (config := {decide := true}) [compareCode, pair, xorWord, orWord, setFlag, zeroStatus,
      runDecoded, execInstWithSvc, execLdp, execLogicalShift, execAddSubImm, execCondSelect,
      execStr, execMoveWide, evalLogical, shiftVal, shift64, evalAddSub, subZero, ConditionHolds,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.readReg64,
      State.writeReg, State.writeReg64, State.readReg, RegFile.read, RegFile.write, State.setPState,
      State.advancePC, State.setMem, Memory.readSized, Memory.writeSized, State.spAligned,
      comparisonWord, readWords, r0, r1, r2, r3, k0, k1, k2, k3, w, alignment, BitVec.add_assoc]
  split <;> simp_all
  rename_i unequal
  rw [if_neg (fun h => unequal h.1.1 h.1.2 h.2.1 h.2.2)]

theorem scalarReject_effect (s : State) (q : s.mem.canWrite (s.readReg64 .x22) 8 = true) :
    FlagEffect s (runDecoded scalarReject s) 0#64 8#64 := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at q
  constructor <;>
    simp (config := {decide := true}) [scalarReject, setFlag, zeroStatus, runDecoded, execInstWithSvc,
      execStr, execMoveWide, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      State.advancePC, State.readReg64, State.writeReg, State.readReg, RegFile.read, RegFile.write,
      State.setMem, Memory.writeSized, q, BitVec.add_assoc]
  rfl

end Crypto.Ed25519.Verify.ARM64

import Proofs.Secp256k1ECDH.Code
import Proofs.Secp256k1PublicKey.Arithmetic
import Proofs.P256PointLoad.ARMCoordinates
import Proofs.BlsSecretKey.ARMDecision

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs modulusLimbs compareModulus compare_effect)
open Crypto.BlsSecretKey.ARM64 (Reads)

set_option maxRecDepth 15000
set_option maxHeartbeats 4600000

def rejectStatus : Instr := .moveWide .W64 .MOVZ .x0 4 0

def combine : List Instr :=
  [.logicalShift .W64 .ORR .x6 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x7 .x11 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x6 .x6 .x7 .LSL 0]

def loadOrder : List Instr :=
  [.adr false .x17 0x1944#64,
   .ldp .W64 false .x13 .x14 (.Offset .x17 0),
   .ldp .W64 false .x15 .x16 (.Offset .x17 16)]

def prepareGate : List Instr := ([rejectStatus] ++ combine) ++ loadOrder

theorem run_append (left right : List Instr) (s : State) :
    runDecoded (left ++ right) s = runDecoded right (runDecoded left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons i more ih => exact ih _

def selectGate : Instr := .condSelect .W64 .CSEL .x6 .x6 .xzr .CC
def rejectGate : Instr := .cbz .W64 false .x6 104#64

def gate : List Instr := (prepareGate ++ compareModulus) ++ [selectGate, rejectGate]

theorem gate_bytes : span 21 13 = gate := by decide +kernel

def orderAt (s : State) : BitVec 64 := s.pc + 0x1954#64

structure Prepared (s t : State) : Prop where
  combined : t.readReg64 .x6 = limbOr (limbs s)
  orderWords : modulusLimbs t = readLimbs s.mem (orderAt s)
  scalar : limbs t = limbs s
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  status : t.readReg64 .x0 = 4#64
  pc : t.pc = s.pc + 28#64

private def statusSet (s : State) := (s.writeReg64 .x0 4#64).setPC (s.pc + 4#64)

private theorem set_status (s : State) : runDecoded [rejectStatus] s = statusSet s := by
  simp [rejectStatus, statusSet, runDecoded, execInstWithSvc, execMoveWide, State.advancePC, State.setPC,
    State.writeReg64, State.writeReg]

private def combined (s : State) : State :=
  let lo := s.writeReg64 .x6 ((limbs s).low ||| (limbs s).midLow)
  let hi := lo.writeReg64 .x7 ((limbs s).midHigh ||| (limbs s).high)
  (hi.writeReg64 .x6 (limbOr (limbs s))).setPC (s.pc + 12#64)

private theorem combine_effect (s : State) : runDecoded combine s = combined s := by
  simp (config := {decide := true}) [combine, combined, limbs, limbOr, runDecoded, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.or_assoc]

private def loadAt (s : State) := s.pc + 0x1944#64

private def orderLoaded (s : State) : State :=
  let addr := loadAt s
  let words := readLimbs s.mem addr
  let first := (s.writeReg64 .x17 addr).writeReg64 .x13 words.low
  let second := (first.writeReg64 .x14 words.midLow).writeReg64 .x15 words.midHigh
  (second.writeReg64 .x16 words.high).setPC (s.pc + 12#64)

private theorem load_effect (s : State) (readable : Reads s.mem (loadAt s)) :
    runDecoded loadOrder s = orderLoaded s := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  simp (config := {decide := true}) [loadAt, loadOrder, orderLoaded, readLimbs, runDecoded, execInstWithSvc,
    execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc] at *
  all_goals simp_all [BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem gate_prepared (s : State) (readable : Reads s.mem (orderAt s)) :
    Prepared s (runDecoded prepareGate s) := by
  have location : loadAt (combined (statusSet s)) = orderAt s := by
    change s.pc + 4#64 + 12#64 + 0x1944#64 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have ready : Reads (combined (statusSet s)).mem (loadAt (combined (statusSet s))) := by
    rw [location]
    exact readable
  rw [prepareGate, run_append, run_append, set_status, combine_effect, load_effect _ ready]
  constructor <;> simp only [orderLoaded, location]
  all_goals
    simp (config := {decide := true}) [combined, statusSet, limbOr, limbs, modulusLimbs,
      State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, RegFile.read, RegFile.write,
      BitVec.add_assoc]
  all_goals try rfl


end Crypto.Secp256k1.ECDH.ARM64

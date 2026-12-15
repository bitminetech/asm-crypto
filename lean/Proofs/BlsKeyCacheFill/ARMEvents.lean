import Proofs.BlsKeyCacheFill.ARMPath

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}


open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Imported (instructionObservation InstructionObservation dataAccesses DataAccess addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.X25519.Mul.ARM64 (mov)
open Arm64
set_option maxHeartbeats 7000000

def straight (pc sp : Word) : List (List DataAccess) → List InstructionObservation
  | [] => []
  | a :: rest => ⟨pc,pc+4#64,sp,sp,a⟩ :: straight (pc+4#64) sp rest

def two (pc sp target : Word) (data : List DataAccess := []) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,data⟩,⟨pc+4#64,target,sp,sp,[]⟩]

theorem end_events (s : State) :
    decodedEvents checkEnd s = two s.pc s.sp (tested s).pc := by
  unfold tested
  rw [bounds_bytes.2.2.2.2]
  simp (config := {decide := true}) [compareEnd,two,decodedEvents,instructionObservation,runDecoded,
    dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,evalAddSub,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,RegFile.read,RegFile.write,State.setPC,State.advancePC]
  split <;> rfl

theorem iterate_events (s : State) :
    decodedEvents iterate s = two s.pc s.sp (next s).pc := by
  rfl

theorem compare_end_events (s : State) :
    decodedEvents compareEnd s = two s.pc s.sp (runDecoded compareEnd s).pc := by
  simp (config := {decide := true}) [compareEnd,two,decodedEvents,instructionObservation,runDecoded,
    dataAccesses,execInstWithSvc,execAddSubImm,execAddSubShift,evalAddSub,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,RegFile.read,RegFile.write,State.setPC,State.advancePC]
  split <;> rfl

theorem tag_events (s : State) (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    decodedEvents statusGate s = two s.pc s.sp (tagged s).pc [⟨false,s.readReg64 .x24,8⟩] := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at read
  simp (config := {decide := true}) [tagged,statusGate,two,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execLdr,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.setPC,MemWidth.bytes,read]
  split <;> rfl

theorem address_events (s : State) (r : s.mem.canRead (s.readReg64 .x22 + 8#64) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true) :
    decodedEvents addresses s = straight s.pc s.sp
      [[⟨false,s.readReg64 .x22+8#64,8⟩],[],[⟨false,s.readReg64 .x22+16#64,8⟩],[],[],[]] := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r c
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,straight,
    addresses,MemWidth.bytes,execInstWithSvc,execAddSubShift,evalAddSub,shiftVal,shift64,execMoveWide,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    execDataProc3,BitVec.add_assoc,r,c]

theorem compare_start_events (s : State) :
    decodedEvents compareStart s = straight s.pc s.sp [[],[],[]] := by
  rfl

def pairReads (pc sp a b : Word) := straight pc sp
  [[⟨false,a,8⟩,⟨false,a+8#64,8⟩],[⟨false,b,8⟩,⟨false,b+8#64,8⟩],[],[],[],[]]

theorem compare_pair_events (s : State)
    (a : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x13+8#64) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (d : s.mem.canRead (s.readReg64 .x14+8#64) 8 = true) :
    decodedEvents comparePair s = pairReads s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at a b c d
  simp (config := {decide := true}) [pairReads,straight,comparePair,decodedEvents,instructionObservation,
    dataAccesses,MemWidth.bytes,execInstWithSvc,execLdp,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,BitVec.add_assoc,a,b,c,d]

theorem Compared.events {a b c n : Word} (h : Compared s t a b c n)
    (a₁ : s.mem.canRead a 8 = true) (a₂ : s.mem.canRead (a+8#64) 8 = true)
    (b₁ : s.mem.canRead b 8 = true) (b₂ : s.mem.canRead (b+8#64) 8 = true) :
    decodedEvents comparePair t = pairReads (s.pc+n) s.sp a b := by
  rw [compare_pair_events t (by rw [h.memory,h.lhs];exact a₁)
    (by rw [h.memory,h.lhs];exact a₂) (by rw [h.memory,h.rhs];exact b₁) (by rw [h.memory,h.rhs];exact b₂),
    h.pc,h.stack,h.lhs,h.rhs]

theorem launch_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    launchTrace s = launchTrace t ∧ (launchTrace s).length = 3 := by
  simp (config := {decide := true}) [launchTrace,prepare,validateArgs_bytes,Child.events,callAt,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,mov,addImm,execInstWithSvc,execLogicalShift,
    evalLogical,execAddSubImm,evalAddSub,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,pc,sp]

end Crypto.BlsKeyCacheFill.ARM64

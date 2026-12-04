import Models.AES128GHASHImage
import Reference.AES128GHASH.Nist
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedOuterControl

open AES128GHASH.Image

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub carry64_sub_ge)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

private def r (n : Nat) : Arm64.Reg := .gpr (BitVec.ofNat 5 n)
private def value (s : Arm64.State) (i : Nat) : BitVec 64 := s.readReg64 (r i)
private def mov (d s : Nat) : Arm64.Instr := .logicalShift .W64 .ORR (r d) .xzr (r s) .LSL 0
private def rev (i : Nat) : Arm64.Instr := .dataProc1 .W64 .REV (r i) (r i)
private def movz (d : Nat) (n : BitVec 16) : Arm64.Instr := .moveWide .W64 .MOVZ (r d) n 0
private def eor (d s : Nat) : Arm64.Instr := .logicalShift .W64 .EOR (r d) (r d) (r s) .LSL 0

def image := routineImage (arm64.map Prod.snd)

def beginCode : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 16#12 false,
   .ldp .W64 false (r 4) (r 5) (.Offset (r 0) 0), rev 4, rev 5,
   .ldp .W64 false (r 6) (r 7) (.Offset (r 1) 0), rev 6, rev 7,
   .moveWide .W64 .MOVZ (r 15) 0xe100#16 48]

def emptyGate : List Arm64.Instr := [.cbz .W64 false (r 3) 0xa0#64]

def fullGate : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .xzr (r 3) 16#12 false, .bCond .CS 0x28#64]

def prepareFull : List Arm64.Instr :=
  [.ldp .W64 false (r 9) (r 10) (.PostIndex (r 2) 16), rev 9, rev 10,
   eor 4 9, eor 5 10, .addSubImm .W64 .SUB (r 3) (r 3) 16#12 false,
   movz 8 0, movz 9 0, mov 10 6, mov 11 7, movz 12 128]

def saveProduct : List Arm64.Instr :=
  [mov 4 8, mov 5 9, .b (-156#64)]

def returnCode : List Arm64.Instr :=
  [rev 4, rev 5, .stp .W64 (r 4) (r 5) (.Offset (r 0) 0),
   .addSubImm .W64 .ADD .sp .sp 16#12 false, .ret .lr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in

theorem outer_code_bound :
    checkStraightLine image 0 beginCode = true ∧
    checkStraightLine image 0x20 emptyGate = true ∧
    checkStraightLine image 0x24 fullGate = true ∧
    checkStraightLine image 0x50 prepareFull = true ∧
    checkStraightLine image 0xb4 saveProduct = true ∧
    checkStraightLine image 0xc0 returnCode = true := by decide +kernel

def limbsAt (m : Arm64.Memory) (p : BitVec 64) : Limbs :=
  ⟨Arm64.rev64 (m.read64 p), Arm64.rev64 (m.read64 (p + 8#64))⟩

def rolling (s : Arm64.State) : Limbs := ⟨value s 4, value s 5⟩
def key (s : Arm64.State) : Limbs := ⟨value s 6, value s 7⟩
def count (s : Arm64.State) : BitVec 64 := value s 3
def XOR2 (a b : Limbs) : Limbs := ⟨a.high ^^^ b.high, a.low ^^^ b.low⟩

def readPair (s : Arm64.State) (p : BitVec 64) : Prop :=
  s.mem.canRead p 8 = true ∧ s.mem.canRead (p + 8#64) 8 = true

structure HeaderFrame (s out : Arm64.State) : Prop where
  y : value out 0 = value s 0
  h : value out 1 = value s 1
  link : out.readReg64 .lr = s.readReg64 .lr

theorem HeaderFrame.trans {a b c : Arm64.State} (ab : HeaderFrame a b) (bc : HeaderFrame b c) :
    HeaderFrame a c := ⟨bc.y.trans ab.y, bc.h.trans ab.h, bc.link.trans ab.link⟩

private theorem subtract16 (x : BitVec 64) :
    (Arm64.AddWithCarry64 x 18446744073709551599#64 true).1 = x - 16#64 :=
  addWithCarry64_sub x 16#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem begin_effect (s : Arm64.State) (data : readPair s (value s 0)) (h : readPair s (value s 1)) :
    let out := runDecoded beginCode s
    rolling out = limbsAt s.mem (value s 0) ∧ key out = limbsAt s.mem (value s 1) ∧
    out.sp = s.sp - 16#64 ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.pc = s.pc + 32#64 ∧
    HeaderFrame s out ∧ value out 2 = value s 2 ∧ count out = count s ∧
    value out 15 = 0xe100000000000000#64 := by
  obtain ⟨d0, d1⟩ := data
  obtain ⟨h0, h1⟩ := h
  simp [value, r, Arm64.State.readReg64, Arm64.RegFile.read] at d0 d1 h0 h1
  simp (config := {decide := true}) [beginCode, r, rev, value, rolling, limbsAt, count, key,
    runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, subtract16, Arm64.execLdp,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.execDataProc1, Arm64.execMoveWide,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.lr, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc, d0, d1, h0, h1]
  exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prepare_effect (s : Arm64.State) (data : readPair s (value s 2)) :
    let out := runDecoded prepareFull s
    rolling out = XOR2 (rolling s) (limbsAt s.mem (value s 2)) ∧ key out = key s ∧
    value out 8 = 0#64 ∧ value out 9 = 0#64 ∧ value out 10 = value s 6 ∧ value out 11 = value s 7 ∧
    value out 12 = 128#64 ∧ value out 15 = value s 15 ∧
    out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.pc = s.pc + 44#64 ∧
    HeaderFrame s out ∧ value out 2 = value s 2 + 16#64 ∧ count out = count s - 16#64 := by
  obtain ⟨d0, d1⟩ := data
  simp [value, r, Arm64.State.readReg64, Arm64.RegFile.read] at d0 d1
  simp (config := {decide := true}) [prepareFull, r, rev, eor, movz, mov, value, rolling, limbsAt, count, key, XOR2,
    runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, subtract16,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.execDataProc1, Arm64.execMoveWide,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.lr, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc, d0, d1]
  exact ⟨rfl, rfl, rfl⟩

theorem save_effect (s : Arm64.State) :
    let out := runDecoded saveProduct s
    rolling out = ⟨value s 8, value s 9⟩ ∧ key out = key s ∧ value out 15 = value s 15 ∧
    out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.pc = s.pc - 148#64 ∧
    HeaderFrame s out ∧ value out 2 = value s 2 ∧ count out = count s := by
  simp (config := {decide := true}) [saveProduct, r, mov, value, rolling, key, count,
    runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.lr, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  exact ⟨rfl, rfl, rfl⟩

#print axioms prepare_effect
end AES128GHASH.ARM64

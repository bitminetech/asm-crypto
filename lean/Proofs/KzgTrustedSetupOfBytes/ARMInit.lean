import Proofs.KzgTrustedSetupOfBytes.ARMMoves
import Proofs.KzgTrustedSetupOfBytes.Series

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Wrapper

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.BlsExpandMessageXmd.ARM64 (load)
def setupPC : Series → Nat
  | .lagrange => 88
  | .monomial => 144
  | .second => 196

def loopPC : Series → Nat
  | .lagrange => 100
  | .monomial => 160
  | .second => 212

def callPC : Series → Nat
  | .lagrange => 124
  | .monomial => 176
  | .second => 228

def returnPC : Series → Nat
  | .lagrange => 128
  | .monomial => 180
  | .second => 232

def bumpPC : Series → Nat
  | .lagrange => 132
  | .monomial => 184
  | .second => 236

def nextPC : Series → Nat
  | .lagrange => 144
  | .monomial => 196
  | .second => 248

def sourceReg : Series → Reg
  | .lagrange => .x19
  | .monomial => .x20
  | .second => .x21


def setupOps (c : Series) : List Instr :=
  [.ldr .W64 .X64 false .x23 (.Offset (sourceReg c) 8),
   .addSubShift .W64 .ADD .x23 (sourceReg c) .x23 .LSL 0] ++
  (match c with
   | .lagrange => []
   | .monomial => [.addSubImm .W64 .ADD .x25 .x22 144 true]
   | .second => [.addSubImm .W64 .ADD .x25 .x22 288 true]) ++
  [.moveWide .W64 .MOVZ .x24 0 0]

theorem setup_checked (c : Series) :
    checkStraightLine (routineImage arm64Instructions) (setupPC c) (setupOps c) = true := by
  cases c <;> decide +kernel

def header (c : Series) (s : State) := s.readReg64 (sourceReg c)

def setup (c : Series) (s : State) :=
  let d := s.mem.read64 (header c s + 8#64)
  let u := (s.writeReg64 .x23 d).writeReg64 .x23 (header c s + d)
  let t := match c with
    | .lagrange => u
    | _ => u.writeReg64 .x25 (s.readReg64 .x22 + BitVec.ofNat 64 c.bias)
  (t.writeReg64 .x24 0).setPC (s.pc + BitVec.ofNat 64 (loopPC c - setupPC c))

theorem setup_effect (c : Series) (s : State)
    (h : s.mem.canRead (header c s + 8#64) 8 = true) :
    runDecoded (setupOps c) s = setup c s := by
  cases c <;> simp (config := {decide := true}) [header,sourceReg,State.readReg64,RegFile.read] at h
  all_goals simp (config := {decide := true}) [setupOps,setup,setupPC,loopPC,sourceReg,header,Series.bias,
    runDecoded,execInstWithSvc,execLdr,execAddSubShift,execMoveWide,execAddSubImm,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,h,
    shiftVal,shift64,evalAddSub,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    addWithCarry64_add,RegFile.read,RegFile.write,State.advancePC,State.setPC,BitVec.add_assoc]

def setupLog (c : Series) (s : State) :=
  observations s.pc s.sp (s.pc + BitVec.ofNat 64 (loopPC c - setupPC c))
    (load (header c s + 8#64) :: (match c with | .lagrange => [[]] | _ => [[],[]]))

theorem setup_events (c : Series) (s : State)
    (h : s.mem.canRead (header c s + 8#64) 8 = true) :
    decodedEvents (setupOps c) s = setupLog c s := by
  cases c <;> simp (config := {decide := true}) [header,sourceReg,State.readReg64,RegFile.read] at h
  all_goals simp (config := {decide := true}) [setupOps,setupLog,setupPC,loopPC,sourceReg,header,
    observations,load,decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes,
    execInstWithSvc,execLdr,execAddSubShift,execMoveWide,execAddSubImm,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,h,
    shiftVal,shift64,evalAddSub,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,BitVec.add_assoc]

theorem setup_linked {base : BitVec 64} (c : Series) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (setupPC c))
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : s.mem.canRead (header c s + 8#64) 8 = true) :
    LinkedExecution (imageAt base) s (setupLog c s) (setup c s) := by
  have done : (setup c s).status = .Running := by cases c <;> exact live
  obtain ⟨ev,run⟩ := fragment_replay (setup_checked c) pc image (by rw [setup_effect c s h];exact done)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted (setup_checked c))
  rw [replay_observes run,setup_events c s h,setup_effect c s h] at path
  exact path

#print axioms setup_checked
#print axioms setup_effect
#print axioms setup_events
#print axioms setup_linked

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Wrapper

import Proofs.BlsPairingCheck.ARMProbeRead

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)

def testEvents (s : Arm64.State) : Trace := decodedEvents testPair s

theorem Reading.step (p : Reading q l i j s) (eff : ReadResult l i n k s t)
    : Reading q l i (j+2) t := by
  constructor
  · rw [eff.addr,p.addr]
    rw [show 16#64 = 8#64 + 8#64 from rfl,← BitVec.add_assoc,word_next,word_next]
  · rw [eff.value,p.value,p.addr,eff.same]
    rw [word_next]
    rfl

theorem test_bound (s : Arm64.State) : (testEvents s).length ≤ 5 :=
  (by decide : 3 ≤ 5)

theorem test_public (h : TestReady s) (g : TestReady t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (addr : s.readReg64 .x12 = t.readReg64 .x12) :
    testEvents s = testEvents t := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,d⟩ := g
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d addr
  have z := addr
  rw [addr] at a b
  simp (config := {decide := true}) [testEvents,testPair,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execLdp,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    execLogicalShift,evalLogical,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,pc,sp,z,a,b,c,d]

#print axioms Reading.step
#print axioms test_bound
#print axioms test_public

end Crypto.BlsPairingCheck.ARM64

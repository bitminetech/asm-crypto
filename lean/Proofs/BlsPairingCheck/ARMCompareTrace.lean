import Proofs.BlsPairingCheck.ARMCompareAccess
import Proofs.BlsPairingCheck.ARMCompareStep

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
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

variable {b : Word}


def cmpEvents (s : Arm64.State) : Trace := decodedEvents comparePair s

theorem cmp_limit (s : Arm64.State) : (cmpEvents s).length ≤ 8 :=
  (by decide : 6 ≤ 8)

theorem CheckReady.effect (h : CheckReady s) (p : Pointers l i n k s) :
    Compared l i n k s (runDecoded comparePair s) :=
  compare_step p h.left h.leftHi h.right h.rightHi

theorem cmp_public (h : CheckReady s) (g : CheckReady t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : s.readReg64 .x13 = t.readReg64 .x13) (right : s.readReg64 .x14 = t.readReg64 .x14) :
    cmpEvents s = cmpEvents t := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨e,f,y,w⟩ := g
  unfold CheckRead at a b c d e f y w
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d e f y w left right
  rw [left] at a c
  rw [right] at b d
  simp (config := {decide := true}) [cmpEvents,comparePair,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execLdp,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    execLogicalShift,evalLogical,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,pc,sp,left,right,a,b,c,d,e,f,y,w]

#print axioms cmp_limit
#print axioms CheckReady.effect
#print axioms cmp_public

end Crypto.BlsPairingCheck.ARM64

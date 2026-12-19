import Proofs.BlsPairingCheck.ARMIssue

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
open Crypto.ARM64.Imported (caller_region_write)

theorem issued_limit (s : Arm64.State) : (issued s).length ≤ 3 :=
  (by decide : 2 ≤ 3)

theorem Cursor.issued_public (h : Related start other) (a : Cursor start l 1048 i n k s) (b : Cursor other l 1048 i n k t) :
    issued s = issued t := by
  obtain ⟨pc,sp⟩ := Cursor.common h a b
  have r := a.ptrs.output
  have m := b.ptrs.output
  have can {z base : State} (d : Active base l z) :
      z.mem.canWrite l.valid 8 = true := by
    simpa [Layout.output] using caller_region_write _ _ d.access.frame.output
      (fun p hit => d.access.writes p (.inl hit)) 0 8 (by change 0+8 ≤ 8;decide)
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at r m
  simp (config := {decide := true}) [issued,publish,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execCondSelect,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setMem,pc,sp,r,m,can a.active,can b.active]

#print axioms issued_limit
#print axioms Cursor.issued_public

end Crypto.BlsPairingCheck.ARM64

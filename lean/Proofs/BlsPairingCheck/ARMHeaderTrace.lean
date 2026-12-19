import Proofs.BlsPairingCheck.ARMHeader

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)

open Crypto.ARM64.Imported (instructionObservation dataAccesses caller_region_write)
theorem length_limit (s : Arm64.State) : (lengthEvents s).length ≤ 3 := by
  exact (by decide : 2 ≤ 3)

variable {other : Arm64.State}

theorem length_public (a : Active start l s) (b : Active other l t)
    (p : Pointers l i 0 0 s) (q : Pointers l i 0 0 t) (pc : s.pc = t.pc) (sp : s.sp = t.sp):
    lengthEvents s = lengthEvents t := by
  have can {z : Arm64.State} {base : Arm64.State} (h : Active base l z) :
      z.mem.canWrite (l.work + 1152#64) 8 = true := by
    have w := h.access.frame.length_word
    simpa [Layout.queue] using caller_region_write _ _ w.valid
      (fun u hit => h.access.writes u (.inr (.inl (w.inside u hit)))) 0 8 (by change 0+8 ≤ 8; decide)
  have r := p.work
  have m := q.work
  simp (config := {decide := true}) [Arm64.State.readReg64,Arm64.RegFile.read] at r m
  simp (config := {decide := true}) [lengthEvents,lengthCode,finalArgs,decodedEvents,instructionObservation,dataAccesses,
    Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.execStr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.State.writeReg,Arm64.State.readReg64,
    Arm64.State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.State.advancePC,
    Arm64.State.setMem,pc,sp,r,m,can a,can b]

#print axioms length_limit
#print axioms length_public

end Crypto.BlsPairingCheck.ARM64

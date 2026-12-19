import Proofs.BlsPairingCheck.ARMLength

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

open Crypto.ARM64.Imported (caller_region_write)

def lengthEvents (s : Arm64.State) : Trace := decodedEvents lengthCode s

theorem Active.header {answer : Bool} {f : Fp12} (h : Active start l s)
    (v : Travel start l s) (pc : s.pc = start.pc + 516#64) (ptr : Pointers l i 0 0 s)
    (scan : Scan l answer [] (memory s) f []) :
    let t := runDecoded lengthCode s
    Motion start l s (lengthEvents s) t ∧ Before start l i 0 0 .final t ∧ LastInput l answer f t := by
  have win := h.access.frame.length_word
  have write := fun p hit => h.access.writes p (.inr (.inl (win.inside p hit)))
  have can : s.mem.canWrite l.queue 8 = true := by
    simpa using caller_region_write _ _ win.valid write 0 8 (by change 0+8 ≤ 8; decide)
  have eff := length_effect ptr can
  have run : Path start.pc s (lengthEvents s) (runDecoded lengthCode s) :=
    fragment_exact (h.placed .wrapper) length_checked pc (eff.1.live.trans h.live)
  have imp := stored_impact h.access.frame h.fits win eff.2.2.1
  have step : Motion start l s (lengthEvents s) (runDecoded lengthCode s) :=
    ⟨run,h.advance run eff.1 imp.keeps,eff.1,imp⟩
  have last := scan.header h.access.frame eff.2.2.1
  refine ⟨step,⟨step.active,step.travel v,?_,eff.2.2.2⟩,last.1,last.2⟩
  rw [eff.2.1,pc,BitVec.add_assoc]
  rfl

#print axioms Active.header

end Crypto.BlsPairingCheck.ARM64

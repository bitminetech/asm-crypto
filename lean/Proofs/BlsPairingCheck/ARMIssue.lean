import Proofs.BlsPairingCheck.ARMPublish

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

def issued (s : Arm64.State) : Trace := decodedEvents publish s

theorem Cursor.issue (h : Cursor start l 1048 i n k s) :
    let t := runDecoded publish s
    Path start.pc s (issued s) t ∧ Active start l t ∧ Preserved s t ∧
    t.pc = start.pc + 1056#64 ∧
    memory t = (memory s).write64 l.valid (if zeroFlag s then 1 else 0) := by
  have a := h.active
  have ptr := h.ptrs.output
  have v := a.access.frame
  have write := fun p hit => a.access.writes p (.inl hit)
  have can : s.mem.canWrite l.valid 8 = true := by
    simpa [Layout.output] using caller_region_write _ _ v.output write 0 8 (by change 0+8 ≤ 8;decide)
  have eff := publish_effect (l := l) ptr can
  have run : Path start.pc s (issued s) (runDecoded publish s) :=
    fragment_exact (a.placed .wrapper) publish_checked h.pc (eff.1.live.trans a.live)
  refine ⟨run,⟨⟨v,fun q hit => keep_read run q 1 (a.access.reads q hit),
    fun q hit => keep_write run q 1 (a.access.writes q hit)⟩,fun j => run.keeps_code (a.placed j),
    a.fits,eff.1.stack.trans a.top,a.stackAligned,eff.1.live.trans a.live,a.links⟩,eff.1,?_,eff.2.2⟩
  rw [eff.2.1,h.pc,BitVec.add_assoc]
  rfl

#print axioms Cursor.issue

end Crypto.BlsPairingCheck.ARM64

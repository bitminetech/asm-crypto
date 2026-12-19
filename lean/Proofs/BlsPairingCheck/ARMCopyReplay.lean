import Proofs.BlsPairingCheck.ARMCopyBody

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

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}

open Crypto.ARM64.Imported (caller_region_read caller_region_write)

theorem Cursor.start_copy (h : Cursor start l 480 i n k s) :
    let t := runDecoded readyCopy s
    Motion start l s (startEvents s) t ∧ Cursor start l (copyAt 0) i n k t ∧
      memory t = memory s ∧ Index l 0 t := by
  have eff := setup_copy h.ptrs
  have run : Path start.pc s (startEvents s) (runDecoded readyCopy s) :=
    fragment_exact (h.active.placed .wrapper) copy_checked.1 h.pc (eff.1.live.trans h.active.live)
  have imp : Impact l (stack start) (memory s) (memory (runDecoded readyCopy s)) := by
    rw [eff.2.2.1]
    exact .refl _ _ _
  have step : Motion start l s (startEvents s) (runDecoded readyCopy s) :=
    ⟨run,h.active.advance run eff.1 imp.keeps,eff.1,imp⟩
  refine ⟨step,h.advance step ?_ eff.2.2.2.1,eff.2.2.1,eff.2.2.2.2⟩
  rw [eff.2.1,h.pc,BitVec.add_assoc]
  rfl

theorem Cursor.copy_rights (h : Cursor start l 488 i n k s) (idx : Index l j s) (hj : j < 72) :
    s.mem.canRead (s.readReg64 .x11 + s.readReg64 .x9) 8 = true ∧
      s.mem.canWrite (s.readReg64 .x20 + s.readReg64 .x9) 8 = true := by
  have p := h.active.access
  have r := p.frame.copy_src hj
  have w := p.frame.copy_dst hj
  have rd := fun q hit => p.reads q (.inr (.inr (.inl (r.inside q hit))))
  have wr := fun q hit => p.writes q (.inr (.inl (w.inside q hit)))
  have read : s.mem.canRead (word l.temp j) 8 = true := by
    simpa using caller_region_read _ _ r.valid rd 0 8 (by change 0+8 ≤ 8;decide)
  have write : s.mem.canWrite (word l.work j) 8 = true := by
    simpa using caller_region_write _ _ w.valid wr 0 8 (by change 0+8 ≤ 8;decide)
  rw [idx.fromTemp,h.ptrs.work,idx.idx]
  exact ⟨read,write⟩

#print axioms Cursor.start_copy
#print axioms Cursor.copy_rights

end Crypto.BlsPairingCheck.ARM64

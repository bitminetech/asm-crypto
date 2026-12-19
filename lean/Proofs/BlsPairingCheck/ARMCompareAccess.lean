import Proofs.BlsPairingCheck.ARMCompareCode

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

def CheckRead (s : Arm64.State) (a : Word) : Prop :=
  s.mem.canRead a 8 = true

structure CheckSpan (s : Arm64.State) (a b : Word) : Prop where
  left : ∀ j < 6, CheckRead s (word a j)
  right : ∀ j < 6, CheckRead s (word b j)

structure CheckReady (s : Arm64.State) : Prop where
  left : CheckRead s (s.readReg64 .x13)
  right : CheckRead s (s.readReg64 .x14)
  leftHi : CheckRead s (s.readReg64 .x13 + 8#64)
  rightHi : CheckRead s (s.readReg64 .x14 + 8#64)

theorem CheckSpan.keep (h : CheckSpan s a b) (same : memory t = memory s) :
    CheckSpan t a b := by
  change t.mem = s.mem at same
  constructor
  · intro j hj
    unfold CheckRead
    rw [same]
    exact h.left j hj
  · intro j hj
    unfold CheckRead
    rw [same]
    exact h.right j hj

theorem check_span (s : Arm64.State) (v : (copiedRegion a 6).Valid)
    (align : a.toNat % 8 = 0) (read : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion a 6)) :
    ∀ j < 6, CheckRead s (word a j) := by
  intro j hj
  have w : Window (copiedRegion a 6) (copiedRegion a 6) :=
    ⟨v,fun _ h => h,align⟩
  have part := w.part (8*j) 8 (by change _ ≤ 8*6;omega) (by decide) (by omega)
  have can : s.mem.canRead (word a j) 8 = true := by
    simpa [BlsFp12Conjugate.slice,copiedRegion,word] using caller_region_read _ _ part.valid
      (fun p hit => read p (part.inside p hit)) 0 8 (by change 0+8 ≤ 8; decide)
  exact can

theorem Cursor.check_span {off : Nat} (h : Cursor start l off i n k s) (d : OneData start l) :
    CheckSpan s l.temp (oneBase start.pc) := by
  obtain ⟨r,allowed⟩ := h.one_access d
  have w := h.active.access.frame.work_window.part 576 48 (by change _ ≤ 4608;decide) (by decide) (by decide)
  exact ⟨BlsPairingCheck.ARM64.check_span s w.valid w.aligned
    (fun p hit => h.active.access.reads p (.inr (.inr (.inl (w.inside p hit))))),
    BlsPairingCheck.ARM64.check_span s r.valid r.aligned allowed.first.reads⟩

theorem Comparing.ready (h : Comparing l a j s) (c : CheckSpan s l.temp a)
    (fit : j + 2 ≤ 6) : CheckReady s := by
  constructor
  · rw [h.left]
    exact c.left j (by omega)
  · rw [h.right]
    exact c.right j (by omega)
  · rw [h.left,word_next]
    exact c.left (j+1) fit
  · rw [h.right,word_next]
    exact c.right (j+1) fit

#print axioms CheckSpan.keep
#print axioms check_span
#print axioms Cursor.check_span
#print axioms Comparing.ready

end Crypto.BlsPairingCheck.ARM64

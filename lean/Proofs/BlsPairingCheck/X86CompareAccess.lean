import Proofs.BlsPairingCheck.X86CompareCode

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

variable {b : Word}

def CheckRead (auth : Authority) (_s : X86.Cpu) (a : Word) : Prop :=
  ∀ j < 8, CanRead auth (a + BitVec.ofNat 64 j)

structure CheckSpan (auth : Authority) (s : X86.Cpu) (a b : Word) : Prop where
  left : ∀ j < 6, CheckRead auth s (word a j)
  right : ∀ j < 6, CheckRead auth s (word b j)

structure CheckReady (auth : Authority) (s : X86.Cpu) : Prop where
  left : CheckRead auth s (s.regs.get .rcx)
  right : CheckRead auth s (s.regs.get .rdx)
  live : s.ms = none

omit [FeatureProfile] in
theorem CheckSpan.keep (h : CheckSpan auth s a b) (_same : memory t = memory s) :
    CheckSpan auth t a b := by
  exact ⟨h.left,h.right⟩

omit [FeatureProfile] in
theorem check_span (s : X86.Cpu) (v : (copiedRegion a 6).Valid)
    (align : a.toNat % 8 = 0) (read : Allows (CanRead auth) (copiedRegion a 6)) :
    ∀ j < 6, CheckRead auth s (word a j) := by
  intro j hj
  have w : Window (copiedRegion a 6) (copiedRegion a 6) :=
    ⟨v,fun _ h => h,align⟩
  have part := w.part (8*j) 8 (by change _ ≤ 8*6;omega) (by decide) (by omega)
  intro k hk
  exact read _ (part.inside _ (caller_region_contains_offset _ part.valid k hk))

theorem Cursor.check_span {off : Nat} (h : Cursor start auth l off i n k s) (d : OneData start auth l) :
    CheckSpan auth s l.temp (oneBase start.rip) := by
  obtain ⟨r,allowed⟩ := h.one_access d
  have w := h.active.access.frame.work_window.part 576 48 (by change _ ≤ 4608;decide) (by decide) (by decide)
  exact ⟨BlsPairingCheck.X86_64.check_span s w.valid w.aligned
    (fun p hit => h.active.access.reads p (.inr (.inr (.inl (w.inside p hit))))),
    BlsPairingCheck.X86_64.check_span s r.valid r.aligned allowed.first.reads⟩

omit [FeatureProfile] in
theorem Comparing.ready (h : Comparing l a j s) (c : CheckSpan auth s l.temp a)
    (fit : j + 1 ≤ 6) (live : s.ms = none) : CheckReady auth s := by
  constructor
  · rw [h.left]
    exact c.left j (by omega)
  · rw [h.right]
    exact c.right j (by omega)
  · exact live

#print axioms CheckSpan.keep
#print axioms check_span
#print axioms Cursor.check_span
#print axioms Comparing.ready

end Crypto.BlsPairingCheck.X86_64

import Proofs.BlsPairingCheck.RISCVCompareCode

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

variable {b : Word}

def CheckRead (s : Crypto.RISCV64.CPU) (a : Word) : Prop :=
  (Crypto.RISCV64.Access.read a .double).permitted s.mem = true

structure CheckSpan (s : Crypto.RISCV64.CPU) (a b : Word) : Prop where
  left : ∀ j < 6, CheckRead s (word a j)
  right : ∀ j < 6, CheckRead s (word b j)

structure CheckReady (s : Crypto.RISCV64.CPU) : Prop where
  left : CheckRead s (s.reg 29)
  right : CheckRead s (s.reg 30)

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

theorem check_span (s : Crypto.RISCV64.CPU) (v : (copiedRegion a 6).Valid)
    (align : a.toNat % 8 = 0) (read : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion a 6)) :
    ∀ j < 6, CheckRead s (word a j) := by
  intro j hj
  have w : Window (copiedRegion a 6) (copiedRegion a 6) :=
    ⟨v,fun _ h => h,align⟩
  have part := w.part (8*j) 8 (by change _ ≤ 8*6;omega) (by decide) (by omega)
  have can : s.mem.canRead (word a j) 8 = true := by
    simpa [BlsFp12Conjugate.slice,copiedRegion,word] using caller_region_read _ _ part.valid
      (fun p hit => read p (part.inside p hit)) 0 8 (by change 0+8 ≤ 8; decide)
  simp [CheckRead,Crypto.RISCV64.Access.permitted,Width.bytes,can,
    show (word a j).toNat % 8 = 0 from part.aligned]

theorem Cursor.check_span {off : Nat} (h : Cursor start sc l off i n k s) (d : OneData start sc l) :
    CheckSpan s l.temp (oneBase start.pc) := by
  obtain ⟨r,allowed⟩ := h.one_access d
  have w := h.active.access.frame.work_window.part 576 48 (by change _ ≤ 4608;decide) (by decide) (by decide)
  exact ⟨BlsPairingCheck.RISCV64.check_span s w.valid w.aligned
    (fun p hit => h.active.access.reads p (.inr (.inr (.inl (w.inside p hit))))),
    BlsPairingCheck.RISCV64.check_span s r.valid r.aligned allowed.first.reads⟩

theorem Comparing.ready (h : Comparing l a j s) (c : CheckSpan s l.temp a)
    (fit : j + 1 ≤ 6) : CheckReady s := by
  constructor
  · rw [h.left]
    exact c.left j (by omega)
  · rw [h.right]
    exact c.right j (by omega)

#print axioms CheckSpan.keep
#print axioms check_span
#print axioms Cursor.check_span
#print axioms Comparing.ready

end Crypto.BlsPairingCheck.RISCV64

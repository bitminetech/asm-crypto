import Proofs.BlsPairingCheck.RISCVCompareTrace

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
variable {src : Word}
def cmpAt (j : Nat) := if j = 6 then 370 else 344

theorem cmp_step (j : Nat) (fit : j < 6) :
    (BitVec.ofNat 64 (6-j) = 1#64 ↔ j+1 = 6) := by
  rw [word_eq (by omega) 1 (by decide)]
  omega

theorem Cursor.next_check (h : Cursor start sc l 344 i n k s)
    (p : Comparing l src j s) (allowed : CheckSpan s l.temp src) (fit : j < 6) :
    let t := runDecoded compareWord s
    Across start sc l i n k (cmpAt (j+1)) s (cmpEvents s) t ∧ Comparing l src (j+1) t := by
  have ok := p.ready allowed fit
  have eff := ok.effect h.ptrs
  have run := fragment_exact h.active.placed h.active.perm comparison_checked.2.1 h.pc ok.grants
  have imp : Impact l (stack start) (memory s) (memory (runDecoded compareWord s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start sc l s (cmpEvents s) (runDecoded compareWord s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  refine ⟨⟨step,eff.same,h.advance step ?_ eff.ptrs⟩,p.next eff fit⟩
  have bind := cmp_step j fit
  rw [eff.pc,p.count,h.pc,cmpAt]
  by_cases last : j+1 = 6 <;> simp only [bind,BitVec.add_assoc,last,if_true,if_false]
  rfl

#print axioms cmp_step
#print axioms Cursor.next_check

end Crypto.BlsPairingCheck.RISCV64

import Proofs.BlsPairingCheck.RISCVProbeStep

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

def foldAt (q : Probe) (j : Nat) :=
  if j = q.words then compareAt q else readAt q

theorem fold_step (q : Probe) (j : Nat) (fit : j < q.words) :
    (BitVec.ofNat 64 (q.words-j) = 1#64 ↔ j+1 = q.words) ∧
    BitVec.ofNat 64 (readAt q) + 16#64 = BitVec.ofNat 64 (compareAt q) := by
  constructor
  · have bound : q.words ≤ 66 := by cases q <;> decide
    rw [word_eq (by omega) 1 (by decide)]
    omega
  · cases q <;> rfl

theorem Cursor.next_read (h : Cursor start sc l (readAt q) i n k s)
    (p : Reading q l i j s) (allowed : q.allowed l i) (fit : j < q.words) :
    let t := runDecoded testWord s
    Across start sc l i n k (foldAt q (j+1)) s (testEvents s) t ∧ Reading q l i (j+1) t := by
  have ok := p.ready (h.active.readable allowed) fit
  have eff := ok.effect h.ptrs
  have run := fragment_exact h.active.placed h.active.perm (probe_checked q).2.1 h.pc ok.grants
  have imp : Impact l (stack start) (memory s) (memory (runDecoded testWord s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start sc l s (testEvents s) (runDecoded testWord s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  refine ⟨⟨step,eff.same,h.advance step ?_ eff.ptrs⟩,p.step eff fit⟩
  have bind := fold_step q j fit
  rw [eff.pc,p.count,h.pc,foldAt]
  by_cases last : j+1 = q.words <;> simp only [bind.1,BitVec.add_assoc,bind.2,last,if_true,if_false]

#print axioms fold_step
#print axioms Cursor.next_read

end Crypto.BlsPairingCheck.RISCV64

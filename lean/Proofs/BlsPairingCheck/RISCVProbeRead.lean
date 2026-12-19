import Proofs.BlsPairingCheck.RISCVProbeEffect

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

def Readable (q : Probe) (l : Layout) (i : Nat) (s : Crypto.RISCV64.CPU) : Prop :=
  ∀ j < q.words, (Crypto.RISCV64.Access.read (word (q.base l i) j) .double).permitted s.mem = true

structure TestReady (s : Crypto.RISCV64.CPU) : Prop where
  grants : DataGrants testWord s

theorem Readable.keep (h : Readable q l i s) (same : memory t = memory s) : Readable q l i t := by
  change t.mem = s.mem at same
  unfold Readable
  rw [same]
  exact h

theorem Active.readable (h : Active start sc l s) (allowed : q.allowed l i) : Readable q l i s := by
  intro j hj
  have w := (h.access.frame.probe allowed).at_word hj
  have ok := fun p hit => h.access.reads p (w.inside p hit)
  have can : s.mem.canRead (word (q.base l i) j) 8 = true := by
    simpa using caller_region_read _ _ w.valid ok 0 8 (by change 0+8 ≤ 8; decide)
  simp [Crypto.RISCV64.Access.permitted,Width.bytes,can,
    show (word (q.base l i) j).toNat % 8 = 0 from w.aligned]

theorem Reading.ready (p : Reading q l i j s) (h : Readable q l i s)
    (fit : j + 1 ≤ q.words) : TestReady s := by
  constructor
  apply BlsG2Double.RISCV64.test_grants
  change (Crypto.RISCV64.Access.read (s.reg 29) .double).permitted s.mem = true
  rw [p.addr]
  exact h j fit

theorem TestReady.effect (_h : TestReady s) (p : Pointers l i n k s) :
    ReadResult l i n k s (runDecoded testWord s) :=
  test_effect p

#print axioms Readable.keep
#print axioms Active.readable
#print axioms Reading.ready
#print axioms TestReady.effect

end Crypto.BlsPairingCheck.RISCV64

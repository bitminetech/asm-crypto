import Proofs.BlsPairingCheck.ARMProbeEffect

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

def Readable (q : Probe) (l : Layout) (i : Nat) (s : Arm64.State) : Prop :=
  ∀ j < q.words, s.mem.canRead (word (q.base l i) j) 8 = true

structure TestReady (s : Arm64.State) : Prop where
  lo : s.mem.canRead (s.readReg64 .x12) 8 = true
  hi : s.mem.canRead (s.readReg64 .x12 + 8#64) 8 = true

theorem Readable.keep (h : Readable q l i s) (same : memory t = memory s) : Readable q l i t := by
  change t.mem = s.mem at same
  unfold Readable
  rw [same]
  exact h

theorem Active.readable (h : Active start l s) (allowed : q.allowed l i) : Readable q l i s := by
  intro j hj
  have w := (h.access.frame.probe allowed).at_word hj
  have ok := fun p hit => h.access.reads p (w.inside p hit)
  have can : s.mem.canRead (word (q.base l i) j) 8 = true := by
    simpa using caller_region_read _ _ w.valid ok 0 8 (by change 0+8 ≤ 8; decide)
  exact can

theorem Reading.ready (p : Reading q l i j s) (h : Readable q l i s)
    (fit : j + 2 ≤ q.words) : TestReady s := by
  constructor
  · rw [p.addr]
    exact h j (by omega)
  · rw [p.addr,word_next]
    exact h (j+1) fit

theorem TestReady.effect (h : TestReady s) (p : Pointers l i n k s) :
    ReadResult l i n k s (runDecoded testPair s) :=
  test_effect p h.lo h.hi

#print axioms Readable.keep
#print axioms Active.readable
#print axioms Reading.ready
#print axioms TestReady.effect

end Crypto.BlsPairingCheck.ARM64

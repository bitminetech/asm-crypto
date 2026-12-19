import Proofs.BlsPairingCheck.RISCVReady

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

open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (stackRegion)

structure RAM (l : Layout) (st : Stack) : Prop where
  input : RAMWindow l.pairs (8 + 432*l.count)
  scratch : RAMWindow l.work 4608
  output : RAMWindow l.valid 8
  stack : RAMWindow st.full.base st.size

variable {l : Layout} {st : Stack} {i k n : Nat}

theorem RAM.child (d : RAM l st) (fit : n ≤ st.depth) (positive : 0 < n) :
    RAMWindow (stackRegion st.child n).base n := by
  rw [← Stack.slice_child fit]
  exact d.stack.offset (k := st.depth - n) (by unfold Stack.size;omega) positive

theorem RAM.entry (d : RAM l st) (hi : i < l.count) :
    RAMWindow (l.current i) 432 :=
  d.input.offset (k := 8 + 432 * i) (by omega) (by decide)

theorem RAM.row (d : RAM l st) (hk : k < 4) :
    RAMWindow (l.row k) 576 :=
  (d.scratch.offset (k := 1152) (size := 2304) (by decide) (by decide)).offset
    (k := 576*k) (by omega) (by decide)

theorem RAM.g1Source (d : RAM l st) (hi : i < l.count) :
    RAMWindow (l.g1Source i).base (l.g1Source i).bytes :=
  d.input.offset (k := 8 + 432 * i) (size := 144) (by omega) (by decide)

theorem RAM.g2Source (d : RAM l st) (hi : i < l.count) :
    RAMWindow (l.g2Source i).base (l.g2Source i).bytes :=
  (d.entry hi).offset (k := 144) (size := 288) (by decide) (by decide)

theorem RAM.g1Dest (d : RAM l st) (hk : k < 4) :
    RAMWindow (l.g1Dest k).base (l.g1Dest k).bytes :=
  (d.row hk).offset (k := 192) (size := 96) (by decide) (by decide)

theorem RAM.g2Dest (d : RAM l st) (hk : k < 4) :
    RAMWindow (l.g2Dest k).base (l.g2Dest k).bytes :=
  (d.scratch.offset (k := 1152) (size := 2304) (by decide) (by decide)).offset
    (k := 576*k) (size := 192) (by omega) (by decide)

#print axioms RAM.child
#print axioms RAM.entry
#print axioms RAM.row
#print axioms RAM.g1Source
#print axioms RAM.g2Source
#print axioms RAM.g1Dest
#print axioms RAM.g2Dest

end Crypto.BlsPairingCheck.RISCV64

import Proofs.BlsPairingCheck.RISCVPairs
import Proofs.BlsPairingCheck.Grants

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

open Crypto.HMACSHA256 (stackRegion)

structure ChildEntry (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (i k : Nat) (site : Site) (s : Crypto.RISCV64.CPU)
    : Prop extends Entered start sc l i k site s where
  access : BlsPairingCheck.Access l (RISCV64.stack start).full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  fits : (RISCV64.stack start).fits
  aligned : (RISCV64.stack start).child.toNat % 16 = 0
  returned : (site.linkValue start.pc).toNat % 2 = 0

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}

theorem Launched.ready (h : Launched start sc l i n k site s) :
    ChildEntry start sc l i k site (site.child start.pc s) :=
  ⟨h.entered,⟨h.active.access.frame,
    fun q hit => h.path.read q (h.active.access.reads q hit),
    fun q hit => h.path.write q (h.active.access.writes q hit)⟩,
    h.active.fits,h.active.stackAligned,h.active.links site⟩

theorem ChildEntry.space (h : ChildEntry start sc l i k site s) {size : Nat} (room : size ≤ 3840) :
    size ≤ (s.reg 2).toNat := by
  rw [h.stack]
  exact le_trans room (Stack.available h.fits)

theorem ChildEntry.g1_bounds (h : ChildEntry start sc l i k .g1 s) (hi : i < l.count) (hk : k < 4) :
    Grants (BlsG1Affine.RISCV64.inputArea s) (BlsG1Affine.RISCV64.outputArea s) (BlsG1Affine.RISCV64.frame s)
      (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have a : G1Args l i k s := h.args
  rw [a.source,a.dest,g1_stack,h.stack]
  exact h.access.affine h.fits (by change 1376 ≤ 3840;decide)
    (h.access.frame.g1Source hi) (h.access.frame.g1Dest hk)

theorem ChildEntry.g1_writes (h : ChildEntry start sc l i k .g1 s) (hk : k < 4) (p : Word)
    (hit : (BlsG1Affine.RISCV64.scope s).exclusive p) : internal l (RISCV64.stack start).full p := by
  have a : G1Args l i k s := h.args
  change (BlsG1Affine.RISCV64.outputArea s).Contains p ∨ (BlsG1Affine.RISCV64.frame s).Contains p at hit
  rw [a.dest,g1_stack,h.stack] at hit
  exact hit.imp ((h.access.frame.g1Dest hk).inside p)
    (Stack.child_in h.fits (by change 1376 ≤ 3840;decide) p)

theorem ChildEntry.g2_bounds (h : ChildEntry start sc l i k .g2 s) (hi : i < l.count) (hk : k < 4) :
    Grants (BlsG2Affine.RISCV64.inputArea s) (BlsG2Affine.RISCV64.outputArea s) (BlsG2Affine.RISCV64.frame s)
      (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have a : G2Args l i k s := h.args.1
  rw [a.source,a.dest,g2_stack,h.stack]
  exact h.access.affine h.fits (by change 1648 ≤ 3840;decide)
    (h.access.frame.g2Source hi) (h.access.frame.g2Dest hk)

theorem ChildEntry.g2_writes (h : ChildEntry start sc l i k .g2 s) (hk : k < 4) (p : Word)
    (hit : (BlsG2Affine.RISCV64.scope s).exclusive p) : internal l (RISCV64.stack start).full p := by
  have a : G2Args l i k s := h.args.1
  change (BlsG2Affine.RISCV64.outputArea s).Contains p ∨ (BlsG2Affine.RISCV64.frame s).Contains p at hit
  rw [a.dest,g2_stack,h.stack] at hit
  exact hit.imp ((h.access.frame.g2Dest hk).inside p)
    (Stack.child_in h.fits (by change 1648 ≤ 3840;decide) p)

#print axioms Launched.ready
#print axioms ChildEntry.space
#print axioms ChildEntry.g1_bounds
#print axioms ChildEntry.g1_writes
#print axioms ChildEntry.g2_bounds
#print axioms ChildEntry.g2_writes

end Crypto.BlsPairingCheck.RISCV64

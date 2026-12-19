import Proofs.BlsPairingCheck.ARMPairs
import Proofs.BlsPairingCheck.Grants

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

open Crypto.HMACSHA256 (stackRegion)

structure ChildEntry (start : Arm64.State) (l : Layout) (i k : Nat) (site : Site) (s : Arm64.State)
    : Prop extends Entered start l i k site s where
  access : BlsPairingCheck.Access l (ARM64.stack start).full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  fits : (ARM64.stack start).fits
  aligned : (ARM64.stack start).child.toNat % 16 = 0
  returned : (site.linkValue start.pc).toNat % 4 = 0

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}

theorem Launched.ready (h : Launched start l i n k site s) :
    ChildEntry start l i k site (site.child start.pc s) :=
  ⟨h.entered,⟨h.active.access.frame,
    fun q hit => keep_read h.path q 1 (h.active.access.reads q hit),
    fun q hit => keep_write h.path q 1 (h.active.access.writes q hit)⟩,
    h.active.fits,h.active.stackAligned,h.active.links site⟩

theorem ChildEntry.spAligned (h : ChildEntry start l i k site s) : s.spAligned = true := by
  rw [Arm64.State.spAligned,h.stack]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (ARM64.stack start).child.toNat &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h.aligned

theorem ChildEntry.space (h : ChildEntry start l i k site s) {size : Nat} (room : size ≤ 3760) :
    size ≤ (s.sp).toNat := by
  rw [h.stack]
  exact le_trans room (Stack.available h.fits)

theorem ChildEntry.g1_bounds (h : ChildEntry start l i k .g1 s) (hi : i < l.count) (hk : k < 4) :
    Grants (BlsG1Affine.ARM64.inputArea s) (BlsG1Affine.ARM64.outputArea s) (BlsG1Affine.ARM64.frame s)
      (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have a : G1Args l i k s := h.args
  rw [a.source,a.dest,g1_stack,h.stack]
  exact h.access.affine h.fits (by change 1280 ≤ 3760;decide)
    (h.access.frame.g1Source hi) (h.access.frame.g1Dest hk)

theorem ChildEntry.g1_writes (h : ChildEntry start l i k .g1 s) (hk : k < 4) (base : Word) (p : Word)
    (hit : (BlsG1Affine.ARM64.scope base s).exclusive p) : internal l (ARM64.stack start).full p := by
  have a : G1Args l i k s := h.args
  change (BlsG1Affine.ARM64.outputArea s).Contains p ∨ (BlsG1Affine.ARM64.frame s).Contains p at hit
  rw [a.dest,g1_stack,h.stack] at hit
  exact hit.imp ((h.access.frame.g1Dest hk).inside p)
    (Stack.child_in h.fits (by change 1280 ≤ 3760;decide) p)

theorem ChildEntry.g2_bounds (h : ChildEntry start l i k .g2 s) (hi : i < l.count) (hk : k < 4) :
    Grants (BlsG2Affine.ARM64.inputArea s) (BlsG2Affine.ARM64.outputArea s) (BlsG2Affine.ARM64.frame s)
      (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have a : G2Args l i k s := h.args.1
  rw [a.source,a.dest,g2_stack,h.stack]
  exact h.access.affine h.fits (by change 1552 ≤ 3760;decide)
    (h.access.frame.g2Source hi) (h.access.frame.g2Dest hk)

theorem ChildEntry.g2_writes (h : ChildEntry start l i k .g2 s) (hk : k < 4) (base : Word) (p : Word)
    (hit : (BlsG2Affine.ARM64.scope base s).exclusive p) : internal l (ARM64.stack start).full p := by
  have a : G2Args l i k s := h.args.1
  change (BlsG2Affine.ARM64.outputArea s).Contains p ∨ (BlsG2Affine.ARM64.frame s).Contains p at hit
  rw [a.dest,g2_stack,h.stack] at hit
  exact hit.imp ((h.access.frame.g2Dest hk).inside p)
    (Stack.child_in h.fits (by change 1552 ≤ 3760;decide) p)

#print axioms Launched.ready
#print axioms ChildEntry.spAligned
#print axioms ChildEntry.space
#print axioms ChildEntry.g1_bounds
#print axioms ChildEntry.g1_writes
#print axioms ChildEntry.g2_bounds
#print axioms ChildEntry.g2_writes

end Crypto.BlsPairingCheck.ARM64

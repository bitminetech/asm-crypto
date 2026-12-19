import Proofs.BlsPairingCheck.X86Pairs
import Proofs.BlsPairingCheck.Grants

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

open Crypto.HMACSHA256 (stackRegion)

structure ChildEntry (start : X86.Cpu) (auth : Authority) (l : Layout) (i k : Nat) (site : Site) (s : X86.Cpu)
    : Prop extends Entered start auth l i k site s where
  access : BlsPairingCheck.Access l (X86_64.stack start).full (CanRead auth) (CanWrite auth)
  fits : (X86_64.stack start).fits
  aligned : (X86_64.stack start).child.toNat % 16 = 8
  returned : canonical (site.linkValue start.rip) = true

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}

theorem Launched.ready (h : Launched start auth l i n k site s) :
    ChildEntry start auth l i k site (site.child start.rip s) :=
  ⟨h.entered,h.active.access,
    h.active.fits,h.active.stackAligned,h.active.links site⟩

theorem ChildEntry.space (h : ChildEntry start auth l i k site s) {size : Nat} (room : size ≤ 3624) :
    size ≤ (s.regs.get .rsp).toNat := by
  rw [h.stack]
  exact le_trans room (Stack.available h.fits)

theorem ChildEntry.g1_bounds (h : ChildEntry start auth l i k .g1 s) (hi : i < l.count) (hk : k < 4) :
    Grants (BlsG1Affine.X86_64.inputArea s) (BlsG1Affine.X86_64.outputArea s) (BlsG1Affine.X86_64.frame s)
      (CanRead auth) (CanWrite auth) := by
  have a : G1Args l i k s := h.args
  rw [a.source,a.dest,g1_stack,h.stack]
  exact h.access.affine h.fits (by change 1208 ≤ 3624;decide)
    (h.access.frame.g1Source hi) (h.access.frame.g1Dest hk)

theorem ChildEntry.g1_writes (h : ChildEntry start auth l i k .g1 s) (hk : k < 4) (p : Word)
    (hit : (BlsG1Affine.X86_64.scope s).exclusive p) : internal l (X86_64.stack start).full p := by
  have a : G1Args l i k s := h.args
  change (BlsG1Affine.X86_64.outputArea s).Contains p ∨ (BlsG1Affine.X86_64.frame s).Contains p at hit
  rw [a.dest,g1_stack,h.stack] at hit
  exact hit.imp ((h.access.frame.g1Dest hk).inside p)
    (Stack.child_in h.fits (by change 1208 ≤ 3624;decide) p)

theorem ChildEntry.g2_bounds (h : ChildEntry start auth l i k .g2 s) (hi : i < l.count) (hk : k < 4) :
    Grants (BlsG2Affine.X86_64.inputArea s) (BlsG2Affine.X86_64.outputArea s) (BlsG2Affine.X86_64.frame s)
      (CanRead auth) (CanWrite auth) := by
  have a : G2Args l i k s := h.args.1
  rw [a.source,a.dest,g2_stack,h.stack]
  exact h.access.affine h.fits (by change 1512 ≤ 3624;decide)
    (h.access.frame.g2Source hi) (h.access.frame.g2Dest hk)

theorem ChildEntry.g2_writes (h : ChildEntry start auth l i k .g2 s) (hk : k < 4) (p : Word)
    (hit : (BlsG2Affine.X86_64.scope s).exclusive p) : internal l (X86_64.stack start).full p := by
  have a : G2Args l i k s := h.args.1
  change (BlsG2Affine.X86_64.outputArea s).Contains p ∨ (BlsG2Affine.X86_64.frame s).Contains p at hit
  rw [a.dest,g2_stack,h.stack] at hit
  exact hit.imp ((h.access.frame.g2Dest hk).inside p)
    (Stack.child_in h.fits (by change 1512 ≤ 3624;decide) p)

#print axioms Launched.ready
#print axioms ChildEntry.space
#print axioms ChildEntry.g1_bounds
#print axioms ChildEntry.g1_writes
#print axioms ChildEntry.g2_bounds
#print axioms ChildEntry.g2_writes

end Crypto.BlsPairingCheck.X86_64

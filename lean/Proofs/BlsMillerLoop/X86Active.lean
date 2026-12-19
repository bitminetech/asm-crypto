import Proofs.BlsMillerLoop.X86SweepPublic

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]

variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}

def CodeFixed (b : Buffers) (k : Stack) (start : Cpu) : Prop :=
  ∀ (piece : Piece) (i : Nat), i < byteLength (piece.bytes start) →
    ¬written b k.full (piece.addr start + BitVec.ofNat 64 i)

theorem Placed.keep (h : Placed start s auth) (code : CodeFixed b k start)
    (same : Preserves b k (memory s) (memory t)) : Placed start t auth := by
  refine ⟨?_,h.execute⟩
  intro piece i hi
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same _ (code piece i hi)))).trans (h.image piece i hi)

structure Active (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (s : X86.Cpu) : Prop where
  access : BlsMillerLoop.Access b k.full (CanRead auth) (CanWrite auth)
  placed : Placed start s auth
  fits : k.fits
  top : s.regs.get .rsp = k.body
  layout : k.link = 8 ∧ k.own = 56
  live : s.ms = none
  code : CodeFixed b k start
  safe : ∀ phase : Sweep, canonical (start.rip + BitVec.ofNat 64 phase.repeatAt) = true

theorem Active.advance (h : Active start auth b k s) (_path : Path start auth s es t)
    (top : t.regs.get .rsp = s.regs.get .rsp) (ok : t.ms = none)
    (same : Preserves b k (memory s) (memory t)) :
    Active start auth b k t := by
  exact ⟨h.access,h.placed.keep h.code same,h.fits,top.trans h.top,h.layout,ok,h.code,h.safe⟩

#print axioms Placed.keep
#print axioms Active.advance

end Crypto.BlsMillerLoop.X86_64

import Proofs.BlsPairingCheck.X86Setup
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.X86Active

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
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)

abbrev Trace := List Crypto.X86_64.Event

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}

def CodeFixed (l : Layout) (start : X86.Cpu) : Prop :=
  ∀ (piece : Piece) (i : Nat), i < byteLength (piece.bytes start) →
    ¬written l (stack start).full (piece.addr start + BitVec.ofNat 64 i)

theorem Placed.keep (h : Placed start s auth) (code : CodeFixed l start)
    (same : Keeps l (stack start).full (memory s) (memory t)) : Placed start t auth := by
  refine ⟨?_,h.execute⟩
  · intro piece j hj
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same _ (fun y => code piece j hj (.inr y))))).trans
      (h.image piece j hj)

structure Active (start : X86.Cpu) (auth : Authority) (l : Layout) (s : X86.Cpu) : Prop where
  access : BlsPairingCheck.Access l (stack start).full (CanRead auth) (CanWrite auth)
  placed : Placed start s auth
  fits : (stack start).fits
  top : s.regs.get .rsp = (stack start).body
  stackAligned : (stack start).child.toNat % 16 = 8
  code : CodeFixed l start
  live : s.ms = none
  targets : ∀ site : Site, canonical (start.rip + BitVec.ofInt 64 site.delta) = true
  links : ∀ site : Site, canonical (site.linkValue start.rip) = true

theorem Active.advance (h : Active start auth l s) (_path : Path start auth s es t)
    (p : Preserved s t) (same : Keeps l (stack start).full (memory s) (memory t)) :
    Active start auth l t :=
  ⟨h.access,h.placed.keep h.code same,h.fits,p.stack.trans h.top,h.stackAligned,
   h.code,p.live.trans h.live,h.targets,h.links⟩

#print axioms Placed.keep
#print axioms Active.advance

end Crypto.BlsPairingCheck.X86_64

import Proofs.BlsMillerLoop.X86TransferBack
import Proofs.BlsMillerLoop.X86FieldPair
import Proofs.BlsMillerLoop.X86Events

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
  {phase : Sweep} {i : Nat} {xs : List Pair}

structure Calls (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (s : X86.Cpu) : Prop where
  anchor : ∃ initial : X86.Cpu, k = stack initial
  aligned : Aligned b
  stackAligned : k.child.toNat % 16 = 8
  targets : ∀ site : Site, canonical (start.rip + BitVec.ofInt 64 site.delta) = true
  links : ∀ site : Site, canonical (start.rip + BitVec.ofNat 64 (site.offset + 5)) = true

theorem Calls.after (g : Calls start auth b k s) (_path : Path start auth s es t) :
    Calls start auth b k t :=
  ⟨g.anchor,g.aligned,g.stackAligned,g.targets,g.links⟩

def Site.linkValue (site : Site) (base : Word) := base + BitVec.ofNat 64 (site.offset + 5)

omit [FeatureProfile] in
theorem Site.link (site : Site) (base : Word) (s : X86.Cpu) :
    (site.child base s).mem.readSize .q ((site.child base s).regs.get .rsp) = site.linkValue base :=
  call_link base site.offset site.delta _

structure Launched (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (site : Site) (s : X86.Cpu) : Prop where
  args : Prepared s (execute site.args s) (BitVec.ofNat 64 site.argBytes)
  path : Path start auth s (site.trace start.rip s) (site.child start.rip s)
  dispatch : Dispatch k (memory s) (memory (site.child start.rip s))
  ready : FieldReady b k start (site.child start.rip s) auth

theorem Active.launch (h : Active start auth b k s) (g : Calls start auth b k s) (site : Site)
    (pos : s.rip = start.rip + BitVec.ofNat 64 site.beginAt)
    (prep : Prepared s (execute site.args s) (BitVec.ofNat 64 site.argBytes)) :
    Launched start auth b k site s := by
  obtain ⟨o,eq⟩ := g.anchor
  have sp : s.regs.get .rsp = (stack o).body := h.top.trans (congrArg Stack.body eq)
  have fits : (stack o).fits := eq ▸ h.fits
  have top : (site.child start.rip s).regs.get .rsp = k.child :=
    (prep.child start.rip site.offset site.delta sp).trans (congrArg Stack.child eq.symm)
  have dispatch : Dispatch k (memory s) (memory (site.child start.rip s)) := by
    rw [eq]
    exact prep.dispatch start.rip site.offset site.delta sp fits
  have slot (j : Nat) (hj : j < 8) : CanWrite auth (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
    rw [sp]
    exact h.access.writes _ (.inr (.inr (.inl (Stack.link_in h.fits _ (by
      rw [eq]
      exact Crypto.ARM64.Imported.caller_region_contains_offset _ (Stack.link_valid fits) j hj)))))
  have path := site.replay h.placed pos prep (g.targets site) slot
  have image := h.placed.keep h.code (dispatch.impact h.fits).outside
  refine ⟨prep,path,dispatch,g.aligned,h.fits,top,?_,h.access,image,h.layout.1,prep.live,?_⟩
  · rw [top]
    exact g.stackAligned
  · rw [site.link]
    exact g.links site

#print axioms Calls.after
#print axioms Site.link
#print axioms Active.launch

end Crypto.BlsMillerLoop.X86_64

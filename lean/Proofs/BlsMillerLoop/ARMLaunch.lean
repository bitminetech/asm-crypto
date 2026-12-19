import Proofs.BlsMillerLoop.ARMTransferBack
import Proofs.BlsMillerLoop.ARMFieldPair
import Proofs.BlsMillerLoop.ARMEvents

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

structure Calls (base : Word) (b : Buffers) (k : Stack) (s : Arm64.State) : Prop where
  anchor : ∃ initial : Arm64.State, k = stack initial
  aligned : Aligned b
  stackAligned : k.child.toNat % 16 = 0
  code : ∀ j, (programAt base j).CodeLoaded s.mem
  links : ∀ site : Site, (base + BitVec.ofNat 64 (site.offset + 4)).toNat % 4 = 0

theorem Calls.after (g : Calls base b k s) (path : Path base s es t) :
    Calls base b k t :=
  ⟨g.anchor,g.aligned,g.stackAligned,fun j => path.keeps_code (g.code j),g.links⟩

def Site.linkValue (site : Site) (base : Word) := base + BitVec.ofNat 64 (site.offset + 4)


theorem Site.link (site : Site) (base : Word) (s : Arm64.State) :
    (site.child base s).readReg64 .lr = site.linkValue base :=
  call_link base site.offset site.delta _

structure Launched (base : Word) (b : Buffers) (k : Stack) (site : Site) (s : Arm64.State) : Prop where
  args : Prepared s (runDecoded site.args s) (BitVec.ofNat 64 site.argBytes)
  path : Path base s (site.trace s) (site.child base s)
  dispatch : Dispatch k (memory s) (memory (site.child base s))
  ready : FieldReady b k base (site.child base s)

theorem Active.launch (h : Active base b k s) (g : Calls base b k s) (site : Site)
    (pos : s.pc = base + BitVec.ofNat 64 site.beginAt)
    (prep : Prepared s (runDecoded site.args s) (BitVec.ofNat 64 site.argBytes)) :
    Launched base b k site s := by
  obtain ⟨o,eq⟩ := g.anchor
  have sp : s.sp = (stack o).body := h.top.trans (congrArg Stack.body eq)
  have fits : (stack o).fits := eq ▸ h.fits
  have top : (site.child base s).sp = k.child :=
    (prep.child base site.offset site.delta sp).trans (congrArg Stack.child eq.symm)
  have dispatch : Dispatch k (memory s) (memory (site.child base s)) := by
    rw [eq]
    exact prep.dispatch base site.offset site.delta sp fits
  have path := site.replay h.placed h.live pos prep
  have aligned : (site.child base s).spAligned = true := by
    rw [Arm64.State.spAligned,top]
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change k.child.toNat &&& (2^4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact g.stackAligned
  have live : (site.child base s).status = .Running := prep.live.trans h.live
  refine ⟨prep,path,dispatch,g.aligned,h.fits,top,aligned,?_,live,
    fun j => path.keeps_code (g.code j),?_⟩
  · rw [site.link]
    exact g.links site
  · refine ⟨h.access.frame,?_,?_⟩
    · exact fun p hit => keep_read path p 1 (h.access.reads p hit)
    · exact fun p hit => keep_write path p 1 (h.access.writes p hit)

#print axioms Calls.after
#print axioms Site.link
#print axioms Active.launch

end Crypto.BlsMillerLoop.ARM64

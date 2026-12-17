import Proofs.KzgFrToBytes.X86Child
import Proofs.KzgG1Lincomb.X86Storage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Kzg.G1Fft (Frame)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrCanonical.X86_64
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords modulus)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrCanonical (x86Instructions)
open Crypto.X86_64.FieldReplay (loaded)

namespace Session
variable {w : Session} {s t : Cpu} {b : Bool} {c : Cursor}

def canonicalAt (w : Session) := receiver w.adx w.base .canonical

structure CanonicalImage (rom : Region → Prop) (base : Address) (authority : Crypto.Baseline.Authority) (cpu : Cpu) : Prop where
  text : rom (codeRegion base)
  product : rom (multiplyCodeRegion base)
  pool : rom (constantsRegion base)
  code : loaded x86Instructions base cpu
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) cpu
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (multiplyBase base)) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (multiplyBase base) 32 = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

def CanonicalLoaded (k : Storage w) := ∀ (b : Bool) (s : Cpu), SameImage k.rom (w.entry b) s →
  CanonicalImage k.rom w.canonicalAt (w.auth b) s

namespace Canonical
variable (k : Storage w) (h : w.Incoming b .canonical c s) (im : CanonicalImage k.rom w.canonicalAt (w.auth b) s)

include h in
theorem source : inputRegion s = factor w.req c := by
  unfold inputRegion
  rw [h.params.1]
  rfl

include h in
theorem target : outputRegion s = scalar w.req c := by
  unfold outputRegion
  rw [h.params.2.1]
  rfl

include h k in
theorem stack_space : Scratch w.frame (wideStack s) := by
  rw [wideStack,stack,h.stack,BitVec.sub_sub]
  exact FrameFit.slice w.layout.good (below := 144) (by decide) (Nat.le_trans (by decide) k.room)

include h k in
theorem owned_space : Scratch w.frame (ownedStack s) := by
  simp only [ownedStack,wideStack,stack,h.stack,BitVec.sub_sub]
  exact FrameFit.slice w.layout.good (below := 144) (by decide) (Nat.le_trans (by decide) k.room)

def call (k : Storage w) (h : w.Incoming b .canonical c s)
    (im : CanonicalImage k.rom w.canonicalAt (w.auth b) s) : Crypto.Kzg.FrCanonical.X86_64.Invocation w.canonicalAt where
  cpu := s
  pc := h.site
  authority := w.auth b
  live := h.live
  stackAlign := h.aligned
  returnCanonical := h.returned
  code := im.code
  multiplyImage := im.multiplyImage
  constantsAlign := im.constantsAlign
  codeRights := im.codeRights
  calleeRights := im.calleeRights
  readConstants := im.readConstants
  modulusImage := im.modulusImage
  inverseImage := im.inverseImage

  inputAlign := by rw [source h];exact (w.layout.scalar h.valid).aligned
  outputAlign := by rw [target h];exact (w.layout.converted h.valid).aligned
  inputValid := by rw [source h];exact (w.layout.scalar h.valid).valid
  outputValid := by rw [target h];exact (w.layout.converted h.valid).valid
  stackValid := (stack_space k h).valid
  outputInput := by rw [source h,target h];exact h.operands.first
  stackInput := by rw [source h];exact (w.layout.scalar h.valid).avoid (stack_space k h)
  stackOutput := by rw [target h];exact (w.layout.converted h.valid).avoid (stack_space k h)
  readInput := by
    rw [source h]
    exact fun p hp => h.active.ready.read p ((w.layout.scalar h.valid).readable p hp)
  readStack := fun p hp => h.active.ready.read p (.inr (w.layout.child p ((stack_space k h).inside p hp)))
  writeStack := fun p hp => h.active.ready.write p (.inr (w.layout.child p ((owned_space k h).inside p hp)))
  writeOutput := by
    rw [target h]
    exact fun p hp => h.active.ready.write p ((w.layout.converted h.valid).writable p hp)
  codeValid := (k.fixed _ im.text).valid
  stackCode := k.below im.text (stack_space k h)
  outputCode := by rw [target h];exact k.safe im.text (w.layout.converted h.valid)
  calleeValid := (k.fixed _ im.product).valid
  stackCallee := k.below im.product (stack_space k h)
  outputCallee := by rw [target h];exact k.safe im.product (w.layout.converted h.valid)
  constantsValid := (k.fixed _ im.pool).valid
  stackConstants := k.below im.pool (stack_space k h)
  outputConstants := by rw [target h];exact k.safe im.pool (w.layout.converted h.valid)

#print axioms call
end Canonical
end Session

end Crypto.Kzg.G1Lincomb.X86_64

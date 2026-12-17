import Proofs.KzgFrToBytes.ARMChild
import Proofs.KzgBatchInverse.ARMRegisters
import Proofs.KzgG1Lincomb.ARMStorage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Kzg.G1Fft (Frame)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrCanonical.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords modulus)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Keccak256 (byteLength)

namespace Session
variable {w : Session} {s t : State} {b : Bool} {c : Cursor}

def canonicalAt (w : Session) := receiver w.base .canonical

structure CanonicalImage (rom : Region → Prop) (base : Address) (cpu : State) : Prop where
  text : rom (codeRegion base)
  product : rom (multiplyRegion base)
  pool : rom (constantsRegion base)
  image : (codeImage base).CodeLoaded cpu.mem
  multiplyImage : (Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)).CodeLoaded cpu.mem
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  constantsMatch : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

def CanonicalLoaded (k : Storage w) := ∀ (b : Bool) (s : State), SameImage k.rom (w.entry b) s →
  CanonicalImage k.rom w.canonicalAt s

namespace Canonical
variable (k : Storage w) (h : w.Incoming b .canonical c s) (im : CanonicalImage k.rom w.canonicalAt s)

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
theorem stack_space : Scratch w.frame (stackRegion s) := by
  rw [stackRegion,locals,h.stack]
  exact FrameFit.slice w.layout.good (below := 128) (by decide) (Nat.le_trans (by decide) k.room)

include h in
theorem aligned_sub (v : Address) (e : v.toNat % 16 = 0) : (s.sp - v) &&& 15#64 = 0#64 := by
  apply Crypto.Kzg.BatchInverse.ARM64.mask_of_aligned
  have := h.aligned
  rw [BitVec.toNat_sub]
  omega

def call (k : Storage w) (h : w.Incoming b .canonical c s)
    (im : CanonicalImage k.rom w.canonicalAt s) : Crypto.Kzg.FrCanonical.ARM64.Invocation w.canonicalAt where
  cpu := s
  pc := h.site
  live := h.live
  stackAligned := beq_iff_eq.mpr (Crypto.Kzg.BatchInverse.ARM64.mask_of_aligned _ h.aligned)
  savedAligned := aligned_sub h _ (by decide)
  localAligned := aligned_sub h 128#64 (by decide)
  returnAligned := h.returned k
  image := im.image
  multiplyImage := im.multiplyImage
  constantAligned := im.constantAligned
  readConstants := im.readConstants
  constantsMatch := im.constantsMatch
  inverseMatch := im.inverseMatch

  inputAligned := by rw [source h];exact (w.layout.scalar h.valid).aligned
  outputAligned := by rw [target h];exact (w.layout.converted h.valid).aligned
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
  writeStack := fun p hp => h.active.ready.write p (.inr (w.layout.child p ((stack_space k h).inside p hp)))
  writeOutput := by
    rw [target h]
    exact fun p hp => h.active.ready.write p ((w.layout.converted h.valid).writable p hp)
  codeValid := (k.fixed _ im.text).valid
  stackCode := k.below im.text (stack_space k h)
  outputCode := by rw [target h];exact k.safe im.text (w.layout.converted h.valid)
  multiplyValid := (k.fixed _ im.product).valid
  stackMultiply := k.below im.product (stack_space k h)
  outputMultiply := by rw [target h];exact k.safe im.product (w.layout.converted h.valid)
  constantsValid := (k.fixed _ im.pool).valid
  stackConstants := k.below im.pool (stack_space k h)
  outputConstants := by rw [target h];exact k.safe im.pool (w.layout.converted h.valid)

#print axioms call
end Canonical
end Session

end Crypto.Kzg.G1Lincomb.ARM64

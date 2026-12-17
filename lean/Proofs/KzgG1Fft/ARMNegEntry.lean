import Proofs.BlsG1Neg.ARM64ActualEqual
import Proofs.KzgG1Fft.ARMScalarService

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Crypto.BlsG1Neg.ARM64Actual
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Poly1305.ARM64 (routineImage)

namespace Session
variable {w : Session} {s t : State} {b : Bool} {c : Cursor}

def negAt (w : Session) := receiver w.base .neg

structure NegImage (rom : Region → Prop) (base : Address) (cpu : State) : Prop where
  text : rom (wrapperRegion base)
  child : rom (childRegion base)
  data : rom (modulusRegion base)
  wrapperImage : (routineImage image base).CodeLoaded cpu.mem
  childImage : (Crypto.BlsFpNeg.ARM64.Standard.Actual.image (childBase base)).CodeLoaded cpu.mem
  readModulus : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  modulus : Crypto.BlsFpNeg.ARM64.Standard.Actual.readWords cpu.mem (modulusRegion base).base = Crypto.BlsFpNeg.modulusWords

def NegLoaded (k : Storage w) := ∀ (b : Bool) (s : State), SameImage k.rom (w.entry b) s →
  NegImage k.rom w.negAt s

namespace Neg
variable (k : Storage w) (h : w.Incoming b .neg c s) (im : NegImage k.rom w.negAt s)

theorem point (m : Arm64.Memory) (p : Address) : pointAt m p = readPoint m p := by
  simp only [pointAt,coordinate,Fin.val_zero,Nat.mul_zero,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  rfl

include h in
theorem input : wholePoint (s.readReg64 .x0) = mulSlot w.frame := by

  rw [h.params.1]
  rfl

include h in
theorem output : wholePoint (s.readReg64 .x1) = buffer w.frame := by

  rw [h.params.2.1]
  rfl

include h k in
theorem space : Scratch w.frame (frameRegion s) := by
  rw [frameRegion,h.stack]
  exact Scratch.slice w.layout.good (below := 96) (by decide) (Nat.le_trans (by decide) k.room)

def call (k : Storage w) (h : w.Incoming b .neg c s) (im : NegImage k.rom w.negAt s) :
    Crypto.BlsG1Neg.ARM64Actual.Invocation w.negAt where
  cpu := s
  pc := h.site
  stackAligned := beq_iff_eq.mpr (Crypto.Kzg.BatchInverse.ARM64.mask_of_aligned _ h.aligned)
  returnAligned := h.returned k
  inputAligned := h.operands.x.aligned |> fun z => by rw [h.params.1];exact z
  outputAligned := by rw [h.params.2.1];exact w.layout.work.aligned
  inputPoint := by
    rw [point,h.params.1]
    exact (show PointInput (view s) (mulSlot w.frame) from h.input).1
  disjoint := by rw [input h,output h];exact flip_disjoint h.operands.first
  frameOutput := by rw [output h];exact w.layout.work.avoid (space k h)
  wrapperImage := im.wrapperImage
  childImage := im.childImage
  readModulus := im.readModulus
  modulus := im.modulus
  inputValid := by rw [input h];exact w.layout.temp.valid
  outputValid := by rw [output h];exact w.layout.work.valid
  frameValid := (space k h).valid
  wrapperValid := (k.fixed _ im.text).valid
  childValid := (k.fixed _ im.child).valid
  modulusValid := (k.fixed _ im.data).valid
  live := h.live
  frameAligned := by
    apply Crypto.Kzg.BatchInverse.ARM64.mask_of_aligned
    have := h.aligned
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  frameInput := by rw [input h];exact w.layout.temp.avoid (space k h)
  readInput := by rw [input h];exact fun p hp => h.active.ready.read p (w.layout.temp.readable p hp)
  writeOutput := by rw [output h];exact fun p hp => h.active.ready.write p (w.layout.work.writable p hp)
  readFrame := fun p hp => h.active.ready.read p (.inr ((space k h).area w.layout.good p hp))
  writeFrame := fun p hp => h.active.ready.write p (.inr ((space k h).area w.layout.good p hp))
  frameWrapper := k.below im.text (space k h)
  outputWrapper := by rw [output h];exact k.safe im.text w.layout.work
  frameChild := k.below im.child (space k h)
  outputChild := by rw [output h];exact k.safe im.child w.layout.work
  frameModulus := k.below im.data (space k h)
  outputModulus := by rw [output h];exact k.safe im.data w.layout.work

#print axioms call
end Neg
end Session

end Crypto.Kzg.G1Fft.ARM64

import Proofs.KzgG1Fft.ARMMulCode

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


open Crypto.BlsG1Double (pointRegion pointValue readPoint onCurve decode coordinates)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint residue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.ARM64.Standard

namespace Session.Multiply
variable {w : Session} {s t : State} {b : Bool} {c : Cursor}

def resources (k : Storage w) (h : w.Incoming b .mul c s)
    (im : Code k.rom (address w) s) : Crypto.BlsG1Mul.ARM64.Standard.AmbientCall (address w) where
  cpu := s
  pc := h.site
  loaded := im.loaded
  live := h.live
  curve := (point h).2
  aligned := beq_iff_eq.mpr (Crypto.Kzg.BatchInverse.ARM64.mask_of_aligned _ h.aligned)
  canonical := (point h).1
  memory := {
    stackValid := (space k h).valid
    stackRead := fun p hp => h.active.ready.read p (.inr ((space k h).area w.layout.good p hp))
    stackWrite := fun p hp => h.active.ready.write p (.inr ((space k h).area w.layout.good p hp))
    pointValid := by rw [input h];exact h.operands.x.valid
    pointAway := by rw [input h];exact h.operands.x.avoid (space k h)
    pointRead := by rw [input h];exact fun p hp => h.active.ready.read p (h.operands.x.readable p hp)
    scalarValid := by rw [exponent h];exact h.operands.y.valid
    scalarAway := by rw [exponent h];exact h.operands.y.avoid (space k h)
    scalarRead := by rw [exponent h];exact fun p hp => h.active.ready.read p (h.operands.y.readable p hp)
    outputValid := by rw [output h];exact h.operands.z.valid
    outputAway := by rw [output h];exact h.operands.z.avoid (space k h)
    outputPointAway := by rw [output h,input h];exact h.operands.first
    outputScalarAway := by rw [output h,exponent h];exact h.operands.second
    outputWrite := by rw [output h];exact fun p hp => h.active.ready.write p (h.operands.z.writable p hp)
    outputAligned := by rw [h.params.2.2 (.inl rfl)];exact h.operands.z.aligned
    outputPool := fun op => by rw [output h];exact k.safe (im.addPool op) h.operands.z
    outputOne := by rw [output h];exact k.safe im.singleton h.operands.z
    outputCode := fun i => by rw [output h];exact k.safe (im.addText i) h.operands.z }
  code := {
    doubleLoaded := im.doubleLoaded
    doubleValid := fun i => (k.fixed _ (im.doubleText i)).valid
    doubleAway := fun i => k.below (im.doubleText i) (space k h)
    doublePoolValid := fun q => (k.fixed _ (im.doublePool q)).valid
    doublePoolAway := fun q => k.below (im.doublePool q) (space k h)
    doublePoolRead := im.doublePoolRead
    doubleModulus := im.doubleModulus
    doubleInverse := im.doubleInverse
    addLoaded := im.addLoaded
    addValid := fun i => (k.fixed _ (im.addText i)).valid
    addAway := fun i => k.below (im.addText i) (space k h)
    addPoolValid := fun q => (k.fixed _ (im.addPool q)).valid
    addPoolAway := fun q => k.below (im.addPool q) (space k h)
    addPoolRead := im.addPoolRead
    addModulus := im.addModulus
    addInverse := im.addInverse
    oneValid := (k.fixed _ im.singleton).valid
    oneAway := k.below im.singleton (space k h)
    oneRead := im.oneRead
    one := im.one }

#print axioms resources
end Session.Multiply

end Crypto.Kzg.G1Fft.ARM64

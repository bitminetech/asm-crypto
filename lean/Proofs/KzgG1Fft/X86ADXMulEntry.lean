import Proofs.KzgG1Fft.X86ADXMulCode

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


open Crypto.BlsG1Double (pointRegion pointValue readPoint onCurve decode coordinates)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint residue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.X86_64.ADX
open Crypto.Baseline (Authority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Mul.Standard.X86_64 (callerOwned stackAndLink entryLink ScalarPublic ScalarResult)

namespace Session.MultiplyADX
variable {w : Session} {s t : Cpu} {b : Bool} {c : Cursor}

theorem ra (k : Storage w) (h : w.Incoming b .mul c s) : Scratch w.frame (entryLink s) := by
  rw [entryLink,h.stack]
  exact Scratch.link w.layout.good (Nat.le_trans (by decide) k.room)

def resources (k : Storage w) (h : w.Incoming b .mul c s)
    (im : Code k.rom (address w) (w.auth b) s) : Crypto.BlsG1Mul.Standard.X86_64.ADX.Call (address w) where
  cpu := s
  pc := h.site
  loaded := im.loaded
  live := h.live
  curve := (point h).2
  authority := w.auth b
  imageValid := fun i => (k.fixed _ (im.text i)).valid
  immutable := by
    intro p ha hz
    change (pointOutput s).Contains p ∨ (callerOwned s).Contains p at hz
    rw [output h] at hz
    have clear : ∀ a, k.rom a → ¬a.Contains p := fun a g hp =>
      hz.elim (fun hit => k.safe g h.operands.z p ⟨hit,hp⟩)
        (fun hit => k.below g (space k h) p ⟨hit,hp⟩)
    rcases ha with ⟨i,hp⟩ | (⟨op,hp⟩ | ⟨op,hp⟩ | hp)
    · exact clear _ (im.text i) hp
    · exact clear _ (im.doublePool op) hp
    · exact clear _ (im.addPool op) hp
    · exact clear _ im.singleton hp
  doublePoolValid := fun q => (k.fixed _ (im.doublePool q)).valid
  addPoolValid := fun q => (k.fixed _ (im.addPool q)).valid
  oneValid := (k.fixed _ im.singleton).valid
  stackLinkValid := by
    rw [stackAndLink,h.stack,BitVec.sub_sub]
    exact (Scratch.slice w.layout.good (below := 1888) (size := 1888) (by decide) k.room).valid
  outputValid := by rw [output h];exact h.operands.z.valid
  pointValid := by rw [input h];exact h.operands.x.valid
  scalarValid := by rw [exponent h];exact h.operands.y.valid
  stackOutput := by rw [output h];exact h.operands.z.avoid (space k h)
  stackPoint := by rw [input h];exact h.operands.x.avoid (space k h)
  stackScalar := by rw [exponent h];exact h.operands.y.avoid (space k h)
  outputLink := by rw [output h];exact flip_disjoint (h.operands.z.avoid (ra k h))
  outputPoint := by rw [output h,input h];exact h.operands.first
  outputScalar := by rw [output h,exponent h];exact h.operands.second
  stackRead := fun p hp => h.active.ready.read p (.inr ((space k h).area w.layout.good p hp))
  stackWrite := fun p hp => h.active.ready.write p (.inr ((space k h).area w.layout.good p hp))
  readLink := fun p hp => h.active.ready.read p (.inr ((ra k h).area w.layout.good p hp))
  readPoint := by rw [input h];exact fun p hp => h.active.ready.read p (h.operands.x.readable p hp)
  readScalar := by rw [exponent h];exact fun p hp => h.active.ready.read p (h.operands.y.readable p hp)
  writeOutput := by rw [output h];exact fun p hp => h.active.ready.write p (h.operands.z.writable p hp)
  alignedSP := h.aligned
  alignedOutput := by rw [h.params.2.2 (.inl rfl)];exact h.operands.z.aligned
  target := h.returned
  canonicalInput := (point h).1
  codeAccess := im.codeAccess
  literalRead := im.literalRead
  doubleModulus := im.doubleModulus
  addModulus := im.addModulus
  doubleInverse := im.doubleInverse
  addInverse := im.addInverse
  one := im.one
  doubleTarget := im.doubleTarget
  addTarget := im.addTarget
  doubleCallee := im.doubleCallee
  doubleResume := im.doubleResume
  addCallee := im.addCallee
  addResume := im.addResume
  addDouble := im.addDouble
  addSelector := im.addSelector
  doubleReturn := im.doubleReturn
  selectorReturn := im.selectorReturn

#print axioms resources
end Session.MultiplyADX

end Crypto.Kzg.G1Fft.X86_64

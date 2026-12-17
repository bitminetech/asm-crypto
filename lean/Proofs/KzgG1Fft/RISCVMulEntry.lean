import Proofs.KzgG1Fft.RISCVMulCode

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


open Crypto.BlsG1Double (pointRegion pointValue readPoint onCurve decode coordinates)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint residue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsFp12Conjugate (slice_inside)

namespace Session.Multiply
variable {w : Session} {s t : CPU} {b : Bool} {c : Cursor}

theorem anchor_sp (s : CPU) (pc : Address) :
    ({ Crypto.BlsG1Mul.Standard.RISCV64.prepared s with pc := pc } : CPU).reg 2#5 = s.reg 2#5 - 544#64 := by
  have e : (Crypto.BlsG1Mul.Standard.RISCV64.prepared s).reg 2#5 = s.reg 2#5 - 544#64 := by
    unfold Crypto.BlsG1Mul.Standard.RISCV64.prepared
    rw [Crypto.RISCV64.reg_put]
    rfl
  exact e

theorem saved (k : Storage w) (h : w.Incoming b .mul c s) {a : Region} (g : k.rom a) :
    (savedArea s).Disjoint a := by
  rw [saved_slice]
  exact fun p hp => k.below g (space k h) p ⟨slice_inside _ _ _ (space k h).valid
    (by change 2048 ≤ 2048;decide) (by decide) p hp.1,hp.2⟩

theorem work (k : Storage w) (h : w.Incoming b .mul c s) {a : Region} (g : k.rom a)
    (t : CPU) (ht : t.reg 2#5 = s.reg 2#5 - 544#64) : (activeStack t).Disjoint a := by
  rw [core_slice s _ ht]
  exact fun p hp => k.below g (space k h) p ⟨slice_inside _ _ _ (space k h).valid
    (by change 1936 ≤ 2048;decide) (by decide) p hp.1,hp.2⟩

def resources (k : Storage w) (h : w.Incoming b .mul c s)
    (im : Code k.rom (address w) s) : Crypto.BlsG1Mul.Standard.RISCV64.EntryResources s where
  loaded := im.loaded
  grants := im.grants
  stack := ⟨(space k h).valid,fun p hp => h.active.ready.read p (.inr ((space k h).area w.layout.good p hp)),fun p hp => h.active.ready.write p (.inr ((space k h).area w.layout.good p hp))⟩
  stackAligned := h.aligned
  linkAligned := h.returned
  inputs := {
    pointRead := by rw [input h];exact ⟨h.operands.x.valid,fun p hp => h.active.ready.read p (h.operands.x.readable p hp)⟩
    scalarRead := by rw [exponent h];exact ⟨h.operands.y.valid,fun p hp => h.active.ready.read p (h.operands.y.readable p hp)⟩
    pointAligned := by rw [h.params.1];exact h.operands.x.aligned
    scalarAligned := by rw [h.params.2.1];exact h.operands.y.aligned
    pointAway := by rw [input h];exact h.operands.x.avoid (space k h)
    scalarAway := by rw [exponent h];exact h.operands.y.avoid (space k h) }
  literal := ⟨im.readable,im.aligned,k.below im.literal (space k h),im.infinity⟩
  output := {
    valid := by rw [output h];exact h.operands.z.valid
    aligned := by rw [h.params.2.2 (.inl rfl)];exact h.operands.z.aligned
    writable := by
      rw [output h]
      exact Session.Add.write_window (s := s) h.operands.z.valid h.operands.z.aligned
        (fun p hp => h.active.ready.write p (h.operands.z.writable p hp))
    stackAway := by rw [output h];exact h.operands.z.avoid (space k h)
    literalAway := by rw [output h];exact k.safe im.literal h.operands.z
    poolAway := fun q => by rw [output h];exact k.safe (im.add.pool q) h.operands.z
    oneAway := by rw [output h];exact k.safe im.add.one h.operands.z
    codeAway := fun r => by rw [output h];exact k.safe (im.add.code r) h.operands.z }
  child := {
    double := {
      placed := im.double.placed
      poolValid := fun q => (k.fixed _ (im.double.pool q)).valid
      codeValid := fun r => (k.fixed _ (im.double.code r)).valid
      stackPool := fun q => work k h (im.double.pool q) _ (anchor_sp s (doubleBase s.pc))
      stackCode := fun r => work k h (im.double.code r) _ (anchor_sp s (doubleBase s.pc))
      readPool := im.double.readPool
      modulusMatches := im.double.modulusMatches
      inverseMatches := im.double.inverseMatches }
    doubleSavedPool := fun q => saved k h (im.double.pool q)
    add := {
      placed := im.add.placed
      poolValid := fun q => (k.fixed _ (im.add.pool q)).valid
      codeValid := fun r => (k.fixed _ (im.add.code r)).valid
      stackPool := fun q => work k h (im.add.pool q) _ (anchor_sp s (addBase s.pc))
      stackCode := fun r => work k h (im.add.code r) _ (anchor_sp s (addBase s.pc))
      readPool := im.add.readPool
      oneValid := (k.fixed _ im.add.one).valid
      stackOne := work k h im.add.one _ (anchor_sp s (addBase s.pc))
      readOne := im.add.readOne
      oneMatches := im.add.oneMatches
      modulusMatches := im.add.modulusMatches
      inverseMatches := im.add.inverseMatches }
    addSavedPool := fun q => saved k h (im.add.pool q)
    addSavedOne := saved k h im.add.one }

#print axioms resources
end Session.Multiply

end Crypto.Kzg.G1Fft.RISCV64

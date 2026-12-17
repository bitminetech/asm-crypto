import Proofs.KzgFrToBytes.RISCVChild
import Proofs.KzgG1Lincomb.RISCVStorage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Kzg.G1Fft (Frame)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrCanonical.RISCV64
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords modulus)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (loaded)

namespace Session
variable {w : Session} {s t : CPU} {b : Bool} {c : Cursor}

def canonicalAt (w : Session) := receiver w.base .canonical

structure CanonicalImage (rom : Region → Prop) (base : Address) (cpu : CPU) : Prop where
  text : ∀ i : Crypto.Kzg.FrCanonical.RISCV64.Image, rom (imageRegion base i)
  pool : rom (constantRegion base)
  image : ∀ i : Crypto.Kzg.FrCanonical.RISCV64.Image, loaded i.bytes (i.address base) cpu
  fetchSuffix : ∀ (i : Crypto.Kzg.FrCanonical.RISCV64.Image) (j : Fin 2),
    cpu.mem.read8 (i.address base + BitVec.ofNat 64 (byteLength i.bytes + j.val)) =
      i.fetchSuffix[j.val]!.toBitVec
  executable : ∀ i : Crypto.Kzg.FrCanonical.RISCV64.Image, cpu.mem.canExec (i.address base) (byteLength i.bytes + 2) = true
  codeAlign : base.toNat % 2 = 0
  multiplyAlign : (multiplyBase base).toNat % 2 = 0
  constantAlign : (constantRegion base).base.toNat % 8 = 0
  readConstants : ∀ p, (constantRegion base).Contains p → cpu.mem.canRead p 1 = true
  constants : readLimbs cpu.mem (constantRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

def CanonicalLoaded (k : Storage w) := ∀ (b : Bool) (s : CPU), SameImage k.rom (w.entry b) s →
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
  rw [stackRegion,h.stack]
  exact FrameFit.slice w.layout.good (below := 224) (by decide) (Nat.le_trans (by decide) k.room)

include h im in
theorem disjoint : ∀ p, (scope w.canonicalAt s).shared p → ¬(scope w.canonicalAt s).exclusive p := by
  have sp := stack_space k h
  have z := (w.layout.converted h.valid)
  have x := w.layout.scalar h.valid
  intro p r d
  change (outputRegion s).Contains p ∨ (stackRegion s).Contains p at d
  rw [target h] at d
  rcases r with ⟨i,hp⟩ | hp | hp
  · exact d.elim (fun hit => k.safe (im.text i) z p ⟨hit,hp⟩)
      (fun hit => k.below (im.text i) sp p ⟨hit,hp⟩)
  · exact d.elim (fun hit => k.safe im.pool z p ⟨hit,hp⟩)
      (fun hit => k.below im.pool sp p ⟨hit,hp⟩)
  · rw [source h] at hp
    exact d.elim (fun hit => h.operands.first p ⟨hit,hp⟩)
      (fun hit => x.avoid sp p ⟨hit,hp⟩)

def call (k : Storage w) (h : w.Incoming b .canonical c s)
    (im : CanonicalImage k.rom w.canonicalAt s) : Crypto.Kzg.FrCanonical.RISCV64.Invocation w.canonicalAt where
  cpu := s
  pc := h.site
  stackAlign := h.aligned
  returnAlign := h.returned
  stackRoom := by rw [h.stack];exact (Nat.le_trans (by decide : 224 ≤ 1504) k.room).trans w.layout.good.low_room
  scopeSeparated := disjoint k h im
  imageValid := fun i => (k.fixed _ (im.text i)).valid
  image := im.image
  fetchSuffix := im.fetchSuffix
  executable := im.executable
  codeAlign := im.codeAlign
  multiplyAlign := im.multiplyAlign
  constantAlign := im.constantAlign
  readConstants := im.readConstants
  constants := im.constants
  inverse := im.inverse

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
  writeStack := fun p hp => h.active.ready.write p (.inr (w.layout.child p ((stack_space k h).inside p hp)))
  writeOutput := by
    rw [target h]
    exact fun p hp => h.active.ready.write p ((w.layout.converted h.valid).writable p hp)
  constantValid := (k.fixed _ im.pool).valid

#print axioms call
end Canonical
end Session

end Crypto.Kzg.G1Lincomb.RISCV64

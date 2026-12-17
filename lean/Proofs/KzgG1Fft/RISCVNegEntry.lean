import Proofs.BlsG1Neg.RISCV64ActualEqual
import Proofs.KzgG1Fft.RISCVScalarService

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


open Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Poly1305.RISCV64 (loaded)

namespace Session
variable {w : Session} {s t : CPU} {b : Bool} {c : Cursor}

def negAt (w : Session) := receiver w.base .neg

structure NegImage (rom : Region → Prop) (base : Address) (cpu : CPU) : Prop where
  text : rom (wrapperRegion base)
  child : rom (fpCodeRegion base)
  data : rom (poolRegion base)
  wrapperLoaded : loaded image base cpu
  calleeLoaded : loaded fpCode (calleeBase base) cpu
  baseAligned : base.toNat % 8 = 0
  pool : Crypto.BlsFpNeg.RISCV64.Standard.memoryWords cpu (poolRegion base).base = Crypto.BlsFpNeg.modulusWords
  wrapperExecutable : cpu.mem.canExec base (byteLength image + 2) = true
  fpExecutable : cpu.mem.canExec (calleeBase base) (byteLength fpCode + 2) = true
  readPool : ∀ p, (poolRegion base).Contains p →
    cpu.mem.canRead p 1 = true

def NegLoaded (k : Storage w) := ∀ (b : Bool) (s : CPU), SameImage k.rom (w.entry b) s →
  NegImage k.rom w.negAt s

namespace Neg
variable (k : Storage w) (h : w.Incoming b .neg c s) (im : NegImage k.rom w.negAt s)

theorem point (m : Arm64.Memory) (p : Address) : pointAt m p = readPoint m p := by
  simp only [pointAt,coordinate,Fin.val_zero,Nat.mul_zero,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  rfl

include h in
theorem input : wholePoint (source s) = mulSlot w.frame := by
  unfold source
  rw [h.params.1]
  rfl

include h in
theorem output : wholePoint (destination s) = buffer w.frame := by
  unfold destination
  rw [h.params.2.1]
  rfl

include h k in
theorem space : Scratch w.frame (frameRegion s) := by
  rw [frameRegion,frameBase,h.stack]
  exact Scratch.slice w.layout.good (below := 112) (by decide) (Nat.le_trans (by decide) k.room)

include h im in
theorem separate : ∀ p, (scope w.negAt s).shared p → ¬(scope w.negAt s).exclusive p := by
  have sp := space k h
  have z := w.layout.work
  intro p r d
  change (wholePoint (destination s)).Contains p ∨ (frameRegion s).Contains p at d
  rw [output h] at d
  rcases r with hp | hp | hp | hp
  · exact d.elim (fun hit => k.safe im.text z p ⟨hit,hp⟩)
      (fun hit => k.below im.text sp p ⟨hit,hp⟩)
  · exact d.elim (fun hit => k.safe im.child z p ⟨hit,hp⟩)
      (fun hit => k.below im.child sp p ⟨hit,hp⟩)
  · exact d.elim (fun hit => k.safe im.data z p ⟨hit,hp⟩)
      (fun hit => k.below im.data sp p ⟨hit,hp⟩)
  · rw [input h] at hp
    exact d.elim (fun hit => h.operands.first p ⟨hit,hp⟩)
      (fun hit => w.layout.temp.avoid sp p ⟨hit,hp⟩)

def call (k : Storage w) (h : w.Incoming b .neg c s) (im : NegImage k.rom w.negAt s) :
    Crypto.BlsG1Neg.RISCV64Actual.Invocation w.negAt where
  cpu := s
  pc := h.site
  stackAligned := h.aligned
  returnAligned := h.returned
  inputAligned := h.operands.x.aligned |> fun z => by rw [source,h.params.1];exact z
  outputAligned := by rw [destination,h.params.2.1];exact w.layout.work.aligned
  point := by
    rw [point,source,h.params.1]
    exact (show PointInput (view s) (mulSlot w.frame) from h.input).1
  disjoint := by rw [input h,output h];exact flip_disjoint h.operands.first
  frameDestination := by rw [output h];exact w.layout.work.avoid (space k h)
  wrapperLoaded := im.wrapperLoaded
  calleeLoaded := im.calleeLoaded
  baseAligned := im.baseAligned
  pool := im.pool
  wrapperExecutable := im.wrapperExecutable
  fpExecutable := im.fpExecutable
  inputExtent := by rw [input h];exact w.layout.temp.valid
  outputExtent := by rw [output h];exact w.layout.work.valid
  frameExtent := (space k h).valid
  wrapperExtent := (k.fixed _ im.text).valid
  fpCodeExtent := (k.fixed _ im.child).valid
  poolExtent := (k.fixed _ im.data).valid
  separation := separate k h im
  readable := by
    rw [input h]
    rintro p (hp | hp | hp)
    · exact h.active.ready.read p (w.layout.temp.readable p hp)
    · exact h.active.ready.read p (.inr ((space k h).area w.layout.good p hp))
    · exact im.readPool p hp
  writable := by
    intro p hp
    change (wholePoint (destination s)).Contains p ∨ (frameRegion s).Contains p at hp
    rw [output h] at hp
    exact h.active.ready.write p (hp.elim (w.layout.work.writable p)
      (fun hit => .inr ((space k h).area w.layout.good p hit)))

#print axioms call
end Neg
end Session

end Crypto.Kzg.G1Fft.RISCV64

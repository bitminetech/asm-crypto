import Proofs.BlsG1Neg.X86ActualEqual
import Proofs.KzgG1Fft.X86ScalarService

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


open Crypto.BlsG1Neg.X86Profiles
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)

namespace Session
variable {w : Session} {s t : Cpu} {b : Bool} {c : Cursor}

def negAt (w : Session) := receiver w.adx w.base .neg

structure NegImage (rom : Region → Prop) (accelerated : Bool) (base : Address) (authority : Authority) (cpu : Cpu) : Prop where
  text : rom (wrapperRegion base)
  child : rom (childRegion accelerated base)
  data : rom (constantRegion accelerated base)
  wrapperLoaded : loaded (image accelerated) base cpu
  childLoaded : loaded Crypto.BlsFpNeg.StandardImage.x86Instructions (childBase accelerated base) cpu
  constants : Crypto.BlsFpNeg.X86_64.Standard.memoryWords cpu (constantRegion accelerated base).base = Crypto.BlsFpNeg.modulusWords
  permitsCode : ∀ p, (wrapperRegion base).Contains p ∨ (childRegion accelerated base).Contains p →
    canonical p = true ∧ authority.executable p
  readPool : ∀ p, (constantRegion accelerated base).Contains p →
    canonical p = true ∧ authority.readable p

def NegLoaded (k : Storage w) := ∀ (b : Bool) (s : Cpu), SameImage k.rom (w.entry b) s →
  NegImage k.rom w.adx w.negAt (w.auth b) s

namespace Neg
variable (k : Storage w) (h : w.Incoming b .neg c s) (im : NegImage k.rom w.adx w.negAt (w.auth b) s)

theorem point (m : Arm64.Memory) (p : Address) : pointAt m p = readPoint m p := by
  simp only [pointAt,coordinate,Fin.val_zero,Nat.mul_zero,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  rfl

include h in
theorem input : wholePoint (xSource s) = mulSlot w.frame := by
  unfold xSource
  rw [h.params.1]
  rfl

include h in
theorem output : wholePoint (xDestination s) = buffer w.frame := by
  unfold xDestination
  rw [h.params.2.1]
  rfl

include h k in
theorem space : Scratch w.frame (frameRegion s) := by
  rw [frameRegion,h.stack,BitVec.sub_sub]
  exact Scratch.slice w.layout.good (below := 72) (by decide) (Nat.le_trans (by decide) k.room)

include h k in
theorem ra : Scratch w.frame (returnRegion s) := by
  rw [returnRegion,h.stack]
  exact Scratch.link w.layout.good (Nat.le_trans (by decide) k.room)

include h k in
theorem frame_ra : (frameRegion s).Disjoint (returnRegion s) := by
  have g := w.layout.good
  rw [frameRegion,returnRegion,h.stack,BitVec.sub_sub,show 8#64 + 64#64 = 72#64 by decide]
  have room := k.room.trans g.low_room
  have := w.frame.low.isLt
  intro p hp
  simp only [Region.Contains,BitVec.toNat_sub,BitVec.toNat_ofNat] at hp
  omega

include h im in
theorem separate : ∀ p, (scope w.adx w.negAt s).shared p → ¬(scope w.adx w.negAt s).exclusive p := by
  have sp := space k h
  have z := w.layout.work
  intro p r d
  change (wholePoint (xDestination s)).Contains p ∨ (frameRegion s).Contains p at d
  rw [output h] at d
  rcases r with hp | hp | hp | hp | hp
  · exact d.elim (fun hit => k.safe im.text z p ⟨hit,hp⟩)
      (fun hit => k.below im.text sp p ⟨hit,hp⟩)
  · exact d.elim (fun hit => k.safe im.child z p ⟨hit,hp⟩)
      (fun hit => k.below im.child sp p ⟨hit,hp⟩)
  · exact d.elim (fun hit => k.safe im.data z p ⟨hit,hp⟩)
      (fun hit => k.below im.data sp p ⟨hit,hp⟩)
  · rw [input h] at hp
    exact d.elim (fun hit => h.operands.first p ⟨hit,hp⟩)
      (fun hit => w.layout.temp.avoid sp p ⟨hit,hp⟩)
  · exact d.elim (fun hit => z.avoid (ra k h) p ⟨hp,hit⟩)
      (fun hit => frame_ra k h p ⟨hit,hp⟩)

def call (k : Storage w) (h : w.Incoming b .neg c s) (im : NegImage k.rom w.adx w.negAt (w.auth b) s) :
    Crypto.BlsG1Neg.X86Profiles.Caller w.adx w.negAt where
  cpu := s
  pc := h.site
  stackAligned := h.aligned
  returnCanonical := h.returned
  sourceAligned := h.operands.x.aligned |> fun z => by rw [xSource,h.params.1];exact z
  destinationAligned := by rw [xDestination,h.params.2.1];exact w.layout.work.aligned
  point := by
    rw [point,xSource,h.params.1]
    exact (show PointInput (view s) (mulSlot w.frame) from h.input).1
  disjoint := by rw [input h,output h];exact flip_disjoint h.operands.first
  frameDestination := by rw [output h];exact w.layout.work.avoid (space k h)
  wrapperLoaded := im.wrapperLoaded
  childLoaded := im.childLoaded
  constants := im.constants
  permitsCode := im.permitsCode
  sourceExtent := by rw [input h];exact w.layout.temp.valid
  destinationExtent := by rw [output h];exact w.layout.work.valid
  frameExtent := (space k h).valid
  wrapperExtent := (k.fixed _ im.text).valid
  childExtent := (k.fixed _ im.child).valid
  constantExtent := (k.fixed _ im.data).valid
  separation := separate k h im
  authority := w.auth b
  live := h.live
  returnExtent := (ra k h).valid
  permitsRead := by
    rw [input h]
    rintro p (hp | hp | hp | hp)
    · exact h.active.ready.read p (w.layout.temp.readable p hp)
    · exact h.active.ready.read p (.inr ((ra k h).area w.layout.good p hp))
    · exact h.active.ready.read p (.inr ((space k h).area w.layout.good p hp))
    · exact im.readPool p hp
  permitsWrite := by
    intro p hp
    change (wholePoint (xDestination s)).Contains p ∨ (frameRegion s).Contains p at hp
    rw [output h] at hp
    exact h.active.ready.write p (hp.elim (w.layout.work.writable p)
      (fun hit => .inr ((space k h).area w.layout.good p hit)))

def restrict {accelerated : Bool} {base : Address} (c : Caller accelerated base) :
    Invocation accelerated base := by
  let sc := scope accelerated base c.cpu
  let grants : Authority := ⟨fun p => c.authority.readable p ∧ sc.protected p,
    fun p => c.authority.writable p ∧ sc.exclusive p,
    fun p => c.authority.executable p ∧
      ((wrapperRegion base).Contains p ∨ (childRegion accelerated base).Contains p)⟩
  refine { toCaller := { c with
               authority := grants
               permitsCode := ?_
               permitsRead := ?_
               permitsWrite := ?_ }
           permissions := ⟨fun _ h => h.2, fun _ h => h.2, ?_⟩
           nonWritableCode := ?_ }
  · intro p hit
    exact ⟨(c.permitsCode p hit).1, (c.permitsCode p hit).2, hit⟩
  · intro p hit
    refine ⟨(c.permitsRead p hit).1, (c.permitsRead p hit).2, ?_⟩
    rcases hit with source | ret | frame | constants
    · exact .inl (.inr (.inr (.inr (.inl source))))
    · exact .inl (.inr (.inr (.inr (.inr ret))))
    · exact .inr (.inr frame)
    · exact .inl (.inr (.inr (.inl constants)))
  · intro p hit
    exact ⟨(c.permitsWrite p hit).1, (c.permitsWrite p hit).2, hit⟩
  · intro p executable
    rcases executable.2 with wrapper | child
    · exact .inl (.inl wrapper)
    · exact .inl (.inr (.inl child))
  · intro p executable writable
    apply c.separation p _ writable.2
    exact executable.2.elim Or.inl (fun child => .inr (.inl child))


#print axioms call
end Neg
end Session

end Crypto.Kzg.G1Fft.X86_64

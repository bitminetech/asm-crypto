import Proofs.Ed25519Verify.RISCV64DecodeGeometry
import Proofs.Ed25519Verify.RISCV64DecoderParcels
import Proofs.Ed25519Verify.RISCV64DecoderImages
import Proofs.Ed25519Verify.RISCV64PathUniqueness

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointDecode.RISCV64
  (SamePublic CallerGeometry AmbientResult referenceEncoding fieldStageBound linkedAreas DecoderSchedule DecoderObservations childBase)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt field_view)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run Contained)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register)

def decoderLimit := 23 * fieldStageBound + 384

attribute [local irreducible] decodeCalls fieldAt

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem keptDecoderPlatform {base localScope s serial ev next out tick m}
    (q : CallerGeometry base localScope s)
    (fixed : ∀ r ∈ linkedAreas base, ∀ p, r.Contains p → ¬localScope.exclusive p)
    (observe : DecoderObservations base (view localScope s) ev)
    (serialPath : Crypto.Ed25519.PublicKey.RISCV64.BorrowedSailTrace localScope.protected s ev serial)
    (own : ∀ e ∈ ev, ∀ op ∈ e, CallAccess localScope (memoryEvent op))
    {env : MemorySchedule localScope.protected}
    (ran : DecoderSchedule env tick m s ev next out) (board : ScalarBoard m) (state : StateAgrees m s) :
    KeepsPlatform s out := by
  let images := DecoderImagesHeld.ofGeometry q fixed
  have sites : FetchSites (fun p => Nonempty (PlatformSite localScope s p)) ev := by
    apply (decoder_sites observe).map (t := fun p => Nonempty (PlatformSite localScope s p))
    intro p h
    cases h with
    | wrapper hit => exact images.wrapper.site hit
    | add hit => exact images.add.site hit
    | sub hit => exact images.sub.site hit
    | freeze hit => exact images.freeze.site hit
    | mul hit => exact images.mul.site hit
    | power hit => exact images.power.site hit
  have retained := borrowedPlatform serialPath own sites m board.decode
  obtain ⟨_, actual, path, _, agreement, _⟩ :=
    serialPath.schedule env tick s (BorrowAgreement.refl _ _) m board state
  have eq : out = actual := (uniqueSchedule ran path rfl).2
  intro r hr
  have agree : serial.reg r = actual.reg r := by simp only [CPU.reg, agreement.registers]
  exact (congrArg (fun cpu : CPU => cpu.reg r) eq).trans (agree.symm.trans (retained r hr))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem decoder_pair {base : Addr} {scopeL scopeR localL localR : BorrowScope} {s t : CPU}
    (a : CallerGeometry base localL s) (b : CallerGeometry base localR t)
    (inL : Contained localL scopeL) (inR : Contained localR scopeR)
    (fixedL : ∀ r ∈ linkedAreas base, ∀ p, r.Contains p → ¬localL.exclusive p)
    (fixedR : ∀ r ∈ linkedAreas base, ∀ p, r.Contains p → ¬localR.exclusive p)
    (pcL : s.pc = base) (pcR : t.pc = base) (same : SamePublic s t)
    (envL : Environment scopeL) (envR : Environment scopeR) (tickL tickR : Nat)
    (m n : Machine) (boardL : ScalarBoard m) (boardR : ScalarBoard n)
    (stateL : StateAgrees m s) (stateR : StateAgrees n t) :
    ∃ events ml mr outL outR,
      Progress scopeL envL tickL m s events ml outL ∧ Progress scopeR envR tickR n t events mr outR ∧
      AmbientResult localL s outL (decodeCalls (fieldAt s (s.reg 10#5))) ∧
      AmbientResult localR t outR (decodeCalls (fieldAt t (t.reg 10#5))) ∧
      (∀ p, scopeL.protected p → ¬localL.exclusive p → outL.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬localR.exclusive p → outR.mem.cells p = t.mem.cells p) ∧
      events.length ≤ decoderLimit ∧ KeepsPlatform s outL ∧ KeepsPlatform t outR := by
  let aEnv := inL.environment envL 0
  let bEnv := inR.environment envR 0
  obtain ⟨evL, ml, ol, runL, nextL, sysL, cost, resultL, ownL, ⟨serialL, serialPathL⟩, traceL⟩ :=
    a.observedFromOriginal pcL aEnv.schedule tickL m boardL stateL
  obtain ⟨evR, mr, or, runR, nextR, sysR, _, resultR, ownR, ⟨serialR, serialPathR⟩, traceR⟩ :=
    b.observedFromOriginal pcR bEnv.schedule tickR n boardR stateR
  have publicView : SamePublic (view localL s) (view localR t) := by
    refine ⟨same.stack, same.input, same.output, same.link, ?_⟩
    rw [← referenceEncoding, ← referenceEncoding, view_register, view_register, field_view, field_view]
    exact (referenceEncoding _).trans (same.encoding.trans (referenceEncoding _).symm)
  have equal := traceL.paired traceR (a.viewed.rangeInvocation pcL) (b.viewed.rangeInvocation pcR) publicView
  have left : Run envL tickL m s evL ml ol := by
    have own : Run aEnv tickL m s evL ml ol := runL
    simpa only [Nat.zero_add] using inL.embed envL 0 own
  have right : Run envR tickR n t evR mr or := by
    have own : Run bEnv tickR n t evR mr or := runR
    simpa only [Nat.zero_add] using inR.embed envR 0 own
  refine ⟨evL, ml, mr, ol, or,
    ⟨left, nextL, sysL, fun e he op ho => inL.access (ownL e he op ho)⟩,
    ⟨equal.symm ▸ right, nextR, sysR, ?_⟩, resultL, resultR, ?_, ?_, cost, ?_, ?_⟩
  · intro e he op ho
    exact inR.access (ownR e (equal ▸ he) op ho)
  · intro p held outside
    exact left.keepsCell held (fun e he op ho writing => outside ((ownL e he op ho).2.1 p writing))
  · intro p held outside
    exact right.keepsCell held (fun e he op ho writing => outside ((ownR e he op ho).2.1 p writing))
  · exact keptDecoderPlatform a fixedL traceL serialPathL ownL runL boardL stateL
  · exact keptDecoderPlatform b fixedR traceR serialPathR ownR runR boardR stateR

end Crypto.Ed25519.Verify.RISCV64

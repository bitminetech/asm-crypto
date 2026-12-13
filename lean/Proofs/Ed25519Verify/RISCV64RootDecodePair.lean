import Proofs.Ed25519Verify.RISCV64RootDecode
import Proofs.Ed25519Verify.RISCV64StageRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointDecode.RISCV64
  (AmbientResult CallerGeometry SamePublic referenceEncoding storageArea callOutput)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.Poly1305.RISCV64 (align_link savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure KeyPublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  key : s.reg 10#5 = t.reg 10#5
  keyBytes : fieldAt s (s.reg 10#5) = fieldAt t (t.reg 10#5)

def keyLimit := 21 + decoderLimit

private theorem prefixLength (root mid : CPU) :
    (observePolyCode save root ++ observePolyCode decoderDispatch mid).length = 21 := by
  rw [List.length_append, observePolyCode_length, observePolyCode_length]
  decide +kernel

attribute [local irreducible] fieldAt decodeCalls

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem decode_root_pair {base scopeL scopeR s t text}
    (a : KeyInput base scopeL s text) (b : KeyInput base scopeR t text) (agreement : KeyPublic s t)
    (envL : Environment scopeL) (envR : Environment scopeR) (tickL tickR : Nat)
    (m n : Machine) (boardL : ScalarBoard m) (boardR : ScalarBoard n)
    (stateL : StateAgrees m s) (stateR : StateAgrees n t) :
    ∃ inL inR nextL nextR u v ev,
      Progress scopeL envL tickL m s ev nextL u ∧ Progress scopeR envR tickR n t ev nextR v ∧
      DecodeEntry base s inL ∧ DecodeEntry base t inR ∧
      AmbientResult (decoderScope (base + 0xe90#64) inL) inL u (decodeCalls (fieldAt s (s.reg 10#5))) ∧
      AmbientResult (decoderScope (base + 0xe90#64) inR) inR v (decodeCalls (fieldAt t (t.reg 10#5))) ∧
      Locals s u ∧ Locals t v ∧ u.pc = base + 72#64 ∧ v.pc = base + 72#64 ∧
      Saved s u ∧ Saved t v ∧
      (∀ p, scopeL.protected p → ¬(rootFrame s).Contains p → u.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(rootFrame t).Contains p → v.mem.cells p = t.mem.cells p) ∧
      ev.length ≤ keyLimit ∧ KeepsPlatform s u ∧ KeepsPlatform t v := by
  obtain ⟨midL, tmpL, inL, pathL, abiL, pcL, savedL, callL, heldL, bytesL, prefixFrameL⟩ :=
    decode_prefix a envL tickL m boardL stateL
  obtain ⟨midR, tmpR, inR, pathR, abiR, pcR, savedR, callR, heldR, bytesR, prefixFrameR⟩ :=
    decode_prefix b envR tickR n boardR stateR
  let ea := observePolyCode save s ++ observePolyCode decoderDispatch tmpL
  let eb := observePolyCode save t ++ observePolyCode decoderDispatch tmpR
  have common : ea = eb := entry_trace_matches (a.caller.pc.trans b.caller.pc.symm)
    agreement.stack (pcL.trans pcR.symm)
  have abi : SamePublic inL inR := by
    refine ⟨?_, ?_, ?_, abiL.link.trans abiR.link.symm, ?_⟩
    · rw [abiL.stack, abiR.stack, agreement.stack]
    · rw [abiL.key, abiR.key, agreement.key]
    · rw [abiL.output, abiR.output, abiL.stack, abiR.stack, agreement.stack]
    · rw [← referenceEncoding, ← referenceEncoding, bytesL, bytesR, agreement.keyBytes]
  obtain ⟨tail, nextL, nextR, outL, outR, stepL, stepR, valL, valR, keepL, keepR, cost, gpL, gpR⟩ :=
    decoder_pair callL callR heldL heldR
      (fun r hr p hp h => h.elim (fun hs => callL.stackCode r hr p ⟨hs,hp⟩)
        (fun ho => callL.outputCode r hr p ⟨ho,hp⟩))
      (fun r hr p hp h => h.elim (fun hs => callR.stackCode r hr p ⟨hs,hp⟩)
        (fun ho => callR.outputCode r hr p ⟨ho,hp⟩))
      abiL.atCode abiR.atCode abi envL envR
      (tickL + ea.length) (tickR + eb.length) midL midR (boardL.of_system pathL.system)
      (boardR.of_system pathR.system) pathL.state pathR.state
  have finish {scope root before after : _} (q : KeyInput base scope root text)
      (abi : DecodeEntry base root before) (saved : Saved root before)
      (res : AmbientResult (decoderScope (base + 0xe90#64) before) before after
        (decodeCalls (fieldAt before (before.reg 10#5))))
      (keep : ∀ p, scope.protected p → ¬(decoderScope (base + 0xe90#64) before).exclusive p →
        after.mem.cells p = before.mem.cells p) :
      Locals root after ∧ after.pc = base + 72#64 ∧ Saved root after := by
    have locals : Locals root before := ⟨abi.stack, abi.keepKey, abi.keepMessage, abi.keepSignature, abi.keepFlag⟩
    have link : after.pc = base + 72#64 := by
      rw [res.pc, abi.link]
      apply align_link
      have baseEven : base.toNat % 2 = 0 := by have := q.caller.aligned; omega
      exact even_add baseEven 72 (by decide)
    refine ⟨locals.childReturn res.stack res.saved, link, ?_⟩
    intro i
    apply Eq.trans _ (saved i)
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ram : RAMWindow (savedArea root).base 104 := by
      rw [← savedSlice]
      exact q.caller.frame.offset (by decide) (by decide)
    have fit : 8 * i.val + j.val < 104 := by have := i.isLt; have := j.isLt; omega
    have here := caller_region_contains_offset (savedArea root) ram.noWrap _ fit
    have inside : (rootFrame root).Contains ((savedArea root).base + BitVec.ofNat 64 (8 * i.val + j.val)) := by
      apply regionSlice_inside (rootFrame root) 1888 104 q.caller.frame.noWrap (by change _ ≤ 2000; decide)
      simpa only [savedSlice] using here
    apply keep _ (.inr (q.caller.ownsStack _ inside))
    intro write
    change (storageArea before).Contains _ ∨ (callOutput before).Contains _ at write
    have store : storageArea before = regionSlice (rootFrame root) 544 736 := (childSlice abi.stack (n := 736) (by decide)).symm
    have outEq : callOutput before = regionSlice (rootFrame root) 1280 128 := by
      calc
        callOutput before = slot before 0 128 := by unfold callOutput slot; rw [abi.output, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        _ = regionSlice (rootFrame root) 1280 128 := by simpa only [Nat.add_zero] using (slotSlice abi.stack 0 128).symm
    have savedHit : (regionSlice (rootFrame root) 1888 104).Contains
        ((savedArea root).base + BitVec.ofNat 64 (8 * i.val + j.val)) := by
      rw [savedSlice]
      exact here
    rcases write with h | h
    · exact regionSlices_disjoint _ 544 736 1888 104 q.caller.frame.noWrap (by decide) (by change _ ≤ 2000; decide)
        _ ⟨store ▸ h, savedHit⟩
    · exact regionSlices_disjoint _ 1280 128 1888 104 q.caller.frame.noWrap (by decide) (by change _ ≤ 2000; decide)
        _ ⟨outEq ▸ h, savedHit⟩
  obtain ⟨locL, linkL, slotsL⟩ := finish a abiL savedL valL keepL
  obtain ⟨locR, linkR, slotsR⟩ := finish b abiR savedR valR keepR
  have childWrites {root before scope : _} (a : KeyInput base scope root text)
      (args : DecodeEntry base root before) (p : Addr) :
      (decoderScope (base + 0xe90#64) before).exclusive p → (rootFrame root).Contains p := by
    intro write
    change (storageArea before).Contains p ∨ (callOutput before).Contains p at write
    rcases write with h | h
    · apply regionSlice_inside _ 544 736 a.caller.frame.noWrap (by change _ ≤ 2000; decide)
      rw [show regionSlice (rootFrame root) 544 736 = storageArea before from childSlice args.stack (n := 736) (by decide)]
      exact h
    · apply regionSlice_inside _ 1280 128 a.caller.frame.noWrap (by change _ ≤ 2000; decide)
      have atOutput : callOutput before = slot before 0 128 := by
        unfold callOutput slot
        rw [args.output, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [show 1280 = 1280 + 0 from rfl, slotSlice args.stack, ← atOutput]
      exact h
  have frameL (p : Addr) (hp : scopeL.protected p) (outside : ¬(rootFrame s).Contains p) :
      outL.mem.cells p = s.mem.cells p :=
    (keepL p hp (fun hit => outside (childWrites a abiL p hit))).trans (prefixFrameL p hp outside)
  have frameR (p : Addr) (hp : scopeR.protected p) (outside : ¬(rootFrame t).Contains p) :
      outR.mem.cells p = t.mem.cells p :=
    (keepR p hp (fun hit => outside (childWrites b abiR p hit))).trans (prefixFrameR p hp outside)
  rw [bytesL] at valL
  rw [bytesR] at valR
  have left := pathL.append stepL
  have right := pathR.append stepR
  change Progress scopeR envR tickR n t (eb ++ tail) nextR outR at right
  rw [← common] at right
  refine ⟨inL, inR, nextL, nextR, outL, outR, ea ++ tail, left, right,
    abiL, abiR, valL, valR, locL, locR, linkL, linkR, slotsL, slotsR, frameL, frameR, ?_,
    (fun r h => (gpL r h).trans (abiL.platform r h)),
    (fun r h => (gpR r h).trans (abiR.platform r h))⟩
  have lengthEA : ea.length = 21 := prefixLength s tmpL
  rw [List.length_append, lengthEA, keyLimit]
  omega

end Crypto.Ed25519.Verify.RISCV64

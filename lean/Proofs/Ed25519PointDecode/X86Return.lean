import Proofs.Ed25519PointDecode.X86PublicParts
import Proofs.Ed25519PointDecode.X86Memory

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64
  (returnCode returnSlots releaseFrame release_step restoredState restored_stack_and_link
    restored_register restored_status restored_live savedBase savedOffset frame_saved_memory frame_saved_word)
open Crypto.Ed25519.FePow.X86_64 (pops_granted)
open Crypto.Poly1305.X86_64 (DataGrants caller_leave_execution)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open PointEncode (Encoding)

def SavedLink (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp)

structure ReturnFrame {base : Val} (c : Caller base) (s : Cpu) : Prop where
  saved : ∀ i : Fin 6, s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
    c.cpu.regs.get (savedReg i)
  link : s.mem.readSize .q (c.cpu.regs.get .rsp) = SavedLink c.cpu

attribute [local irreducible] Mem.readSize in
theorem ReturnFrame.kept {base : Val} {c : Caller base} {s t : Cpu}
    (frame : ReturnFrame c s)
    (mem : ∀ p, (savedArea c.cpu).Contains p ∨ (callerLink c.cpu).Contains p → t.mem.read p = s.mem.read p) :
    ReturnFrame c t := by
  constructor
  · intro i
    have fit : (savedArea c.cpu).Valid := by
      rw [savedArea_slice]
      exact slice_valid c.frameValid (by decide : 360 + 48 ≤ 408) (by decide)
    exact (readWord_frame fit _ (by change savedOffset i + 8 ≤ 48; have := i.isLt; simp [savedOffset]; omega)
      (fun p hit => mem p (.inl hit))).trans (frame.saved i)
  · have h := readWord_frame c.linkValid 0 (by decide : 0 + 8 ≤ 8)
      (fun p hit => mem p (.inr hit))
    have w : t.mem.readSize .q (c.cpu.regs.get .rsp) = s.mem.readSize .q (c.cpu.regs.get .rsp) := by
      simpa only [callerLink, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h
    exact w.trans frame.link

def protectedReturn {base : Val} (c : Caller base) (p : Val) : Prop :=
  (savedArea c.cpu).Contains p ∨ (callerLink c.cpu).Contains p

theorem ReturnFrame.outsideWork {base : Val} (c : Caller base) (p : Val) (h : protectedReturn c p) :
    ¬(workSlice c 0 592).Contains p := by
  intro work
  rcases h with saved | link
  · have shape : savedArea c.cpu = workSlice c 600 48 := by
      rw [savedArea_slice, frameArea_slice]
      simp [slice, workSlice, BitVec.add_assoc]
    rw [shape] at saved
    exact Crypto.Ed25519.PointEncode.ARM64.disjointSlices c.storageValid
      (by decide : 0 + 592 ≤ 648) (by decide : 600 + 48 ≤ 648) (by decide) (by decide)
      (by decide : 0 + 592 ≤ 600) p ⟨work, saved⟩
  · exact c.stackSeparate p (slice_inside c.storageValid (by decide : 0 + 592 ≤ 648) (by decide) p work)
      (.inr (.inr link))

theorem ReturnFrame.outsideOutput {base : Val} (c : Caller base) (p : Val) (h : protectedReturn c p) :
    ¬(callerOutput c.cpu).Contains p := by
  intro output
  rcases h with saved | link
  · rw [savedArea_slice] at saved
    have within := slice_inside c.frameValid (by decide : 360 + 48 ≤ 408) (by decide) p saved
    rw [frameArea_slice] at within
    exact c.stackOutput p ⟨slice_inside c.storageValid (by decide : 240 + 408 ≤ 648) (by decide) p within, output⟩
  · exact c.outputSeparate p output (.inr (.inr link))

private theorem returnGrants {base : Val} {c : Caller base} {s : Cpu} (place : Placement base c s) :
    observedDataGrants c.clipped (returnCode 360#64 7) s := by
  change DataGrants c.clipped (returnCode 360#64 7) s
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ place.live]
  refine pops_granted returnSlots c.clipped _ (by exact place.live) (by decide +kernel) ?_
  intro i size p hit
  obtain ⟨j, small, rfl⟩ := hit
  change i < 7 at size
  change j < 8 at small
  have sp : (releaseFrame s 360#64 7).regs.get .rsp = c.cpu.regs.get .rsp - 48#64 := by
    rw [releaseFrame, Regs.get_set_same, place.stack]
    unfold frameBase
    bv_omega
  change canonical ((releaseFrame s 360#64 7).regs.get .rsp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = true ∧ _
  rw [sp]
  by_cases last : i = 6
  · subst i
    have loc : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * 6) + BitVec.ofNat 64 j =
        (callerLink c.cpu).base + BitVec.ofNat 64 j := by
      change c.cpu.regs.get .rsp - 48#64 + 48#64 + BitVec.ofNat 64 j = c.cpu.regs.get .rsp + BitVec.ofNat 64 j
      rw [BitVec.sub_add_cancel]
    rw [loc]
    have here := caller_region_contains_offset _ c.linkValid j small
    have shared : (Borrowed base c.cpu).protected _ := .inl (.inr (.inr here))
    exact ⟨c.address _ shared, c.returnRead _ here, shared⟩
  · have loc : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j =
        (storage c.cpu).base + BitVec.ofNat 64 (600 + 8 * i + j) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      unfold storage
      bv_omega
    rw [loc]
    exact c.stackReadable (c.storageByte (by omega))

structure Returned {base : Val} (c : Caller base) (s out : Cpu) (events : List Event) : Prop where
  path : NativePath base c.clipped s events out
  observed : PublicTrace c [.control .returnToCaller] events
  count : events.length = 8
  live : out.ms = none
  pc : out.rip = SavedLink c.cpu
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : out.regs.get .rax = s.regs.get .rax
  memory : out.mem = s.mem

set_option maxRecDepth 16000 in
theorem returnDecoder {base : Val} {c : Caller base} {s : Cpu} (place : Placement base c s)
    (frame : ReturnFrame c s) (pc : s.rip = base + 1035#64) :
    ∃ out events, Returned c s out events := by
  have linkAddress : s.regs.get .rsp + 360#64 + 48#64 = c.cpu.regs.get .rsp := by
    rw [place.stack, frameBase]
    bv_omega
  have target : canonical (s.mem.readSize .q (s.regs.get .rsp + 360#64 + 48#64)) = true := by
    rw [linkAddress, frame.link]
    exact c.linkCanonical
  have checked := ControlFragment.checked .returnToCaller
  have effect := caller_leave_execution s 360#64 7 place.live target
  let out := run (returnCode 360#64 7) s
  have live : out.ms = none := by
    rw [show out = _ from effect, restored_live]
    exact place.live
  obtain ⟨events, path, count, observed⟩ := entryReplay (c := c) checked pc place.images (returnGrants place) live
  obtain ⟨stack, returned, memory⟩ := restored_stack_and_link s 360#64 7
  refine ⟨out, events, ⟨path, .single (.controlObserved .returnToCaller place pc live observed), count, live, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [show out = _ from effect, returned, linkAddress, frame.link]
  · rw [show out = _ from effect, stack, place.stack, frameBase]
    bv_omega
  · intro i
    rw [show out = _ from effect, restored_register, place.stack]
    have stackBase : frameBase c.cpu + 360#64 = savedBase c.cpu := by unfold frameBase savedBase; bv_omega
    rw [stackBase]
    exact frame.saved i
  · rw [show out = _ from effect, restored_status]
  · rw [show out = _ from effect, memory]

end Crypto.Ed25519.PointDecode.X86_64

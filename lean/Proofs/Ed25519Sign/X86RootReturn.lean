import Proofs.Ed25519Sign.X86RootCopy
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 savedReg Event)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid stackRegion_slice)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (restored_stack_and_link restored_register restored_status restored_live
  savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode callerReturn_tracePublic)

structure Returned (initial out : Cpu) : Prop where
  live : out.ms = none
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64

theorem Cursor.releaseBase {base initial s} (c : Cursor base initial s 350) :
    s.regs.get .rsp + 488#64 = initial.regs.get .rsp - 48#64 := by
  rw [c.stack]
  bv_omega

theorem Cursor.releaseLink {base initial s} (c : Cursor base initial s 350) :
    s.regs.get .rsp + 488#64 + 48#64 = initial.regs.get .rsp := by
  rw [c.releaseBase]
  bv_omega

theorem RootInput.returnBytes {profile base scope initial s events}
    (a : RootInput profile base scope initial) (front : Replay scope initial events s) :
    s.mem.readSize .q (initial.regs.get .rsp) = initial.mem.readSize .q (initial.regs.get .rsp) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  have p : (returnWord initial).Contains (initial.regs.get .rsp + BitVec.ofNat 64 i.val) :=
    caller_region_contains_offset _ a.returnValid i.val i.isLt
  simp only [byteView, Arm64.Memory.ofFn, front.frame _ (a.sharedStable _ (a.returnOwned _ p))]

theorem Cursor.runReturn {profile base scope initial s prev}
    (a : RootInput profile base scope initial) (c : Cursor base initial s 350)
    (front : Replay scope initial prev s) (status : s.regs.get .rax = 0#64) :
    ∃ events, Replay scope s events (returned s) ∧ events.length = 8 ∧
      events = blockObservation restore s ∧
      Returned initial (returned s) ∧ (returned s).mem = s.mem := by
  let e := a.toEntryInput
  have link := a.returnBytes front
  have target : canonical (s.mem.readSize .q (s.regs.get .rsp + 488#64 + 48#64)) = true := by
    rw [c.releaseLink, link]
    exact a.returnCanonical
  have granted (j : Nat) (inside : j < 56) :
      canonical (s.regs.get .rsp + 488#64 + BitVec.ofNat 64 j) = true ∧
      e.localAuthority.readable (s.regs.get .rsp + 488#64 + BitVec.ofNat 64 j) := by
    by_cases saved : j < 48
    · rw [c.releaseBase]
      have p := e.frameOffset 1664 48 j (by decide) saved
      have owns := e.frameOwned _ p
      exact ⟨e.canonical _ (.inr owns), .inr owns, e.readFrame _ p⟩
    · have h : s.regs.get .rsp + 488#64 + BitVec.ofNat 64 j =
          initial.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
        have eq : j = 48 + (j - 48) := by omega
        rw [show BitVec.ofNat 64 j = 48#64 + BitVec.ofNat 64 (j - 48) from by
          conv_lhs => rw [eq]; rw [BitVec.ofNat_add]; rfl, ← BitVec.add_assoc, c.releaseLink]
      rw [h]
      have p := caller_region_contains_offset _ a.returnValid (j - 48) (by change j - 48 < 8; omega)
      have owns := a.returnOwned _ p
      exact ⟨e.canonical _ (.inl owns), .inl owns, a.returnRead _ p⟩
  obtain ⟨events, path, count, trace⟩ := return_replay c.pc c.live (a.imageAfter front)
    e.textAuthority e.localScoped e.ownsText target granted
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link s 488#64 7
  refine ⟨events, path, count, trace, ⟨(restored_live s 488#64 7).trans c.live, ?_, ?_, ?_,
    (restored_status s 488#64 7).trans status⟩, memory⟩
  · rw [returned, stack, c.releaseBase]
    bv_omega
  · rw [returned, pc, c.releaseLink, link]
  · intro i
    rw [returned, restored_register, c.releaseBase]
    have matchSave : (savedArea initial) = ⟨savedBase initial, 48⟩ :=
      stackRegion_slice (initial.regs.get .rsp) 1712 1664 48 (by decide)
    have valid : (savedArea initial).Valid :=
      regionSlice_valid _ _ _ e.frameValid (by change 1712 ≤ 1712; decide)
    have keep :
        s.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) =
          (entered initial).mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      have h : (savedArea initial).Contains
          (savedBase initial + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) := by
        rw [matchSave] at valid ⊢
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        apply caller_region_contains_offset _ valid
        have hi := i.isLt
        have hj := j.isLt
        change 8 * (5 - i.val) + j.val < 48
        omega
      simp only [byteView, Arm64.Memory.ofFn, c.saved _ h]
    change s.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) = _
    rw [keep, (entered_shape initial).2.2.2, ← frame_saved_memory .entry]
    exact frame_saved_word .entry initial i

private theorem observe_eq (code : List Instr) (s : Cpu) :
    blockObservation code s = observeScalarCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    exact congrArg (List.cons (s.rip, i, (Crypto.BlsFpNeg.X86_64.localAccesses s i).getD [])) (ih (step i s))

theorem restoredTrace {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (l : s.ms = none) (r : t.ms = none) :
    blockObservation restore s = blockObservation restore t := by
  rw [observe_eq, observe_eq]
  exact callerReturn_tracePublic 488#64 7 pc sp l r

#print axioms Cursor.runReturn

end Crypto.Ed25519.Sign.X86_64

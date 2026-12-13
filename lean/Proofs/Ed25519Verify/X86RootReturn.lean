import Proofs.Ed25519Verify.X86RootDecode
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 savedReg Event)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid stackRegion_slice)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (restored_stack_and_link restored_register restored_status restored_live
  savedBase savedOffset frame_saved_word frame_saved_memory)
open Native (Replay)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode callerReturn_tracePublic)

structure Returned (initial out : Cpu) (code : Val) : Prop where
  live : out.ms = none
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  status : out.regs.get .rax = code

theorem OuterRegisters.releaseBase {initial s} (c : OuterRegisters initial s) :
    s.regs.get .rsp + 616#64 = initial.regs.get .rsp - 48#64 := by
  rw [c.stack]
  bv_omega

theorem OuterRegisters.releaseLink {initial s} (c : OuterRegisters initial s) :
    s.regs.get .rsp + 616#64 + 48#64 = initial.regs.get .rsp := by
  rw [c.releaseBase]
  bv_omega

theorem EntryInput.returnBytes {profile base scope initial s events}
    (a : EntryInput profile base scope initial) (front : Replay scope initial events s) :
    s.mem.readSize .q (initial.regs.get .rsp) = initial.mem.readSize .q (initial.regs.get .rsp) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  have p : (returnRegion initial).Contains (initial.regs.get .rsp + BitVec.ofNat 64 i.val) :=
    caller_region_contains_offset _ a.returnValid i.val i.isLt
  simp only [byteView, Arm64.Memory.ofFn, front.frame _ (a.frameInput.separate _ (a.returnOwned _ p))]

theorem EntryInput.runReturnStack {profile base scope initial s prev status}
    (a : EntryInput profile base scope initial) (sp : s.regs.get .rsp = initial.regs.get .rsp - 664#64)
    (front : Replay scope initial prev s) (code : s.regs.get .rax = status)
    (pc : s.rip = base + 517#64) (live : s.ms = none)
    (saved : ∀ j < 48, s.mem.read (savedBase initial + BitVec.ofNat 64 j) =
      (entered initial).mem.read (savedBase initial + BitVec.ofNat 64 j)) :
    ∃ events, Replay scope s events (returned s) ∧ events.length = 8 ∧
      events = blockObservation restore s ∧
      Returned initial (returned s) status ∧ (returned s).mem = s.mem := by
  have releaseBase : s.regs.get .rsp + 616#64 = initial.regs.get .rsp - 48#64 := by
    rw [sp]
    bv_omega
  have releaseLink : s.regs.get .rsp + 616#64 + 48#64 = initial.regs.get .rsp := by
    rw [releaseBase]
    bv_omega
  have link := a.returnBytes front
  have target : canonical (s.mem.readSize .q (s.regs.get .rsp + 616#64 + 48#64)) = true := by
    rw [releaseLink, link]
    exact a.returnCanon
  have granted (j : Nat) (inside : j < 56) :
      canonical (s.regs.get .rsp + 616#64 + BitVec.ofNat 64 j) = true ∧
      a.localAuthority.readable (s.regs.get .rsp + 616#64 + BitVec.ofNat 64 j) := by
    by_cases saved : j < 48
    · rw [releaseBase]
      have p := a.frameOffset 1792 48 j (by decide) saved
      have owns := a.frameInput.own _ p
      exact ⟨a.frameInput.canonical _ (.inr owns), .inr owns, a.frameInput.read _ p⟩
    · have h : s.regs.get .rsp + 616#64 + BitVec.ofNat 64 j =
          initial.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
        have eq : j = 48 + (j - 48) := by omega
        rw [show BitVec.ofNat 64 j = 48#64 + BitVec.ofNat 64 (j - 48) from by
          conv_lhs => rw [eq]; rw [BitVec.ofNat_add]; rfl, ← BitVec.add_assoc, releaseLink]
      rw [h]
      have p := caller_region_contains_offset _ a.returnValid (j - 48) (by change j - 48 < 8; omega)
      have owns := a.returnOwned _ p
      exact ⟨a.frameInput.canonical _ (.inl owns), .inl owns, a.returnRead _ p⟩
  obtain ⟨events, path, count, trace⟩ := return_replay pc live (a.rootBytes front)
    a.textAuthority a.localScoped a.ownsText target granted
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link s 616#64 7
  refine ⟨events, Replay.ofSign path, count, trace, ⟨(restored_live s 616#64 7).trans live, ?_, ?_, ?_,
    (restored_status s 616#64 7).trans code⟩, memory⟩
  · rw [returned, stack, releaseBase]
    bv_omega
  · rw [returned, pc, releaseLink, link]
  · intro i
    rw [returned, restored_register, releaseBase]
    have keep :
        s.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) =
          (entered initial).mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      have fit : savedOffset i + j.val < 48 := by
        have hi := i.isLt
        have hj := j.isLt
        change 8 * (5 - i.val) + j.val < 48
        omega
      have same : s.mem.read (savedBase initial + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) =
          (entered initial).mem.read (savedBase initial + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact saved _ fit
      simp only [byteView, Arm64.Memory.ofFn, same]
    change s.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) = _
    rw [keep, (entered_shape initial).2.2.2, ← frame_saved_memory .entry]
    exact frame_saved_word .entry initial i

theorem EntryInput.runReturn {profile base scope initial s prev status}
    (a : EntryInput profile base scope initial) (c : OuterRegisters initial s)
    (front : Replay scope initial prev s) (code : s.regs.get .rax = status)
    (pc : s.rip = base + 517#64) (live : s.ms = none)
    (saved : ∀ j < 48, s.mem.read (savedBase initial + BitVec.ofNat 64 j) =
      (entered initial).mem.read (savedBase initial + BitVec.ofNat 64 j)) :
    ∃ events, Replay scope s events (returned s) ∧ events.length = 8 ∧
      events = blockObservation restore s ∧
      Returned initial (returned s) status ∧ (returned s).mem = s.mem :=
  a.runReturnStack c.stack front code pc live saved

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
  exact callerReturn_tracePublic 616#64 7 pc sp l r

#print axioms EntryInput.runReturn

end Crypto.Ed25519.Verify.X86_64

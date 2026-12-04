import Proofs.BlsG1Neg.X86Path

namespace Crypto.BlsG1Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsG1Neg.ARM64
  (coordinate coordinate_valid coordinateRegion coordinate_inside words_from_cells copied_words pointAt)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64 (writeWords)
open Crypto.X86_64 (byteView byteView_read64 savedReg platformState)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory frame_saved_outside)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  reference : Crypto.BlsG1Neg.Result (pointAt (byteView c.cpu.mem) (source c.cpu))
    (pointAt (byteView out.mem) (destination c.cpu))
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = stack c.cpu + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (X86_64.stack c.cpu)
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem child_after_saved {base : Val} {c : Invocation base} {address : Val}
    (saved : (⟨savedBase c.cpu, 48⟩ : Region).Contains address) :
    ¬(⟨stack c.cpu - 64#64, 8⟩ : Region).Contains address := by
  rw [saved_base] at saved
  let start := (frameRegion c.cpu).base
  change (start + 16#64).toNat ≤ address.toNat ∧ address.toNat < (start + 16#64).toNat + 48 at saved
  have extent := c.frameExtent
  change start.toNat + 64 ≤ 2^64 at extent
  rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)] at saved
  intro child
  change start.toNat ≤ address.toNat ∧ address.toNat < start.toNat + 8 at child
  omega

private theorem restored_saved {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c)
    (f : FpReturned c) (done : Returned (afterFp c.cpu) (complete c.cpu)) (i : Fin 6) :
    (complete c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  rw [done.saved, f.stack, BitVec.add_assoc]
  have addr : stack c.cpu - 56#64 + (8#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
      savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) := by
    rw [← BitVec.add_assoc]
    change stack c.cpu - 56#64 + 8#64 + _ = stack c.cpu - 48#64 + _
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, savedOffset]
    rw [← BitVec.add_assoc (-56#64), show -56#64 + 8#64 = -48#64 by decide +kernel]
  rw [addr]
  have same : (afterFp c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      (Crypto.HMACSHA256.X86_64.enteredFrame .key c.cpu).mem.readSize .q
        (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64, frame_saved_memory]
    apply read64_eq_of_cells
    intro j
    let loc := savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
    have stackLoc : (⟨savedBase c.cpu, 48⟩ : Region).Contains loc := by
      dsimp [loc]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.savedExtent _ (by
        have vi := i.isLt
        have vj := j.isLt
        simp only [savedOffset]
        omega)
    exact f.preserved_cell r p (fun h => c.frameDestination loc ⟨c.savedInside stackLoc, h⟩)
      (child_after_saved stackLoc)
  exact same.trans (frame_saved_word .key c.cpu i)

private theorem one_store {m : Arm64.Memory} {src dst value : Val}
    (aValid : (copyRegion src 6).Valid) (bValid : (copyRegion dst 1).Valid)
    (disjoint : (copyRegion src 6).Disjoint (copyRegion dst 1)) :
    readWords (m.write64 dst value) src = readWords m src := by
  have eq : Crypto.HMACSHA256.ARM64.writeWords m dst (fun _ => value) 1 = m.write64 dst value := by
    simp [Crypto.HMACSHA256.ARM64.writeWords]
  rw [← eq]
  exact separate_words _ aValid bValid disjoint

private theorem source_words {base : Val} (c : Invocation base) (i : Fin 3) :
    readWords (byteView (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6)) (coordinate (source c.cpu) i) =
      readWords (byteView c.cpu.mem) (coordinate (source c.cpu) i) := by
  rw [← frame_saved_memory .key c.cpu]
  apply words_from_cells (coordinate_valid c.sourceExtent i)
  intro p address
  have owns := coordinate_inside c.sourceExtent i address
  have outside := c.separation p (.inr (.inr (.inr (.inl owns))))
  apply byte_view_cell
  exact frame_saved_outside .key c.cpu p
    (caller_outside_delta _ c.savedExtent p (fun h => outside (.inr (c.savedInside h))))

theorem native_value {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c) (f : FpReturned c)
    (done : Returned (afterFp c.cpu) (complete c.cpu)) :
    Crypto.BlsG1Neg.Result (pointAt (byteView c.cpu.mem) (source c.cpu))
      (pointAt (byteView (complete c.cpu).mem) (destination c.cpu)) := by
  have zero (p : Val) : coordinate p 0 = p := BitVec.add_zero p
  have link (i : Fin 3) :
      (coordinateRegion (destination c.cpu) i).Disjoint (⟨stack c.cpu - 64#64, 8⟩ : Region) := by
    intro loc h
    exact c.frameDestination loc ⟨call_slot_inside h.2, coordinate_inside c.destinationExtent i h.1⟩
  rw [done.memory, f.memory]
  apply result_of_coordinates
  · unfold pointAt
    apply congrArg Words.bytes
    rw [writeWords, other_coordinate_words _ c.destinationExtent (by decide : (0 : Fin 3) ≠ 1),
      r.memory, one_store (coordinate_valid c.destinationExtent 0) c.call_slot (link 0),
      p.memory, writeCoordinate, other_coordinate_words _ c.destinationExtent (by decide : (0 : Fin 3) ≠ 2)]
    rw [zero, writeCoordinate, copied_words]
    simpa only [zero] using source_words c 0
  · unfold pointAt
    have now : readWords (writeWords (byteView (called c.cpu).mem) (coordinate (destination c.cpu) 1)
      (answerY c.cpu)) (coordinate (destination c.cpu) 1) = answerY c.cpu := by
      unfold writeWords
      cases answerY c.cpu
      exact fp_words_written _ _ _
    rw [now]
    simpa only [memoryWords_view] using f.reference
  · unfold pointAt
    apply congrArg Words.bytes
    rw [writeWords, other_coordinate_words _ c.destinationExtent (by decide : (2 : Fin 3) ≠ 1),
      r.memory, one_store (coordinate_valid c.destinationExtent 2) c.call_slot (link 2),
      p.memory, writeCoordinate, copied_words, writeCoordinate]
    have separate : (coordinateRegion (source c.cpu) 2).Disjoint (coordinateRegion (destination c.cpu) 0) :=
      fun p h => c.disjoint p ⟨coordinate_inside c.sourceExtent 2 h.1, coordinate_inside c.destinationExtent 0 h.2⟩
    have kept := separate_words (m := byteView (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6))
      (dst := destination c.cpu) (n := 6) (fun j =>
        (byteView (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6)).read64
          (source c.cpu + BitVec.ofNat 64 (8 * j)))
      (coordinate_valid c.sourceExtent 2)
      (by simpa only [coordinateRegion, zero] using coordinate_valid c.destinationExtent 0)
      (by simpa only [coordinateRegion, zero] using separate)
    exact kept.trans (source_words c 2)

private theorem same_view_read {m n : Mem} {p : Val} (same : (byteView m).cells p = (byteView n).cells p) :
    m.read p = n.read p := Crypto.ARM64.Imported.read8_of_cell p same

set_option maxRecDepth 8192 in
theorem native_result {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c) (f : FpReturned c)
    (done : Returned (afterFp c.cpu) (complete c.cpu))
    (platform : platformState (complete c.cpu) = platformState c.cpu) :
    Result c (complete c.cpu) := by
  refine ⟨native_value c p r f done, done.status, ?_, done.link.trans (outer_link_unchanged c p r f),
    done.live.trans f.live, restored_saved c p r f done, platform, ?_⟩
  · rw [done.stack, f.stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · intro address _ outside
    have cell := f.preserved_cell r p (fun h => outside (.inl h)) (fun h => outside (.inr (call_slot_inside h)))
    have saved := frame_saved_outside .key c.cpu address
      (caller_outside_delta _ c.savedExtent address (fun h => outside (.inr (c.savedInside h))))
    have savedLayout := congrArg (fun m : Mem => m.read address) (frame_saved_memory .key c.cpu)
    have effect := congrArg (fun m : Mem => m.read address) done.memory
    exact effect.trans ((same_view_read cell).trans (savedLayout.symm.trans saved))

private theorem point_agrees {base : Val} {c : Invocation base} {m n : Mem}
    (held : KeepsBorrowed (scope base c.cpu) m.read n.read) :
    pointAt (byteView m) (destination c.cpu) = pointAt (byteView n) (destination c.cpu) := by
  have words (i : Fin 3) :=
    words_from_cells (m := byteView m) (n := byteView n) (coordinate_valid c.destinationExtent i)
      (fun p h => byte_view_cell _ _ p (held p (.inr (.inl (coordinate_inside c.destinationExtent i h)))).symm)
  unfold pointAt
  rw [words 0, words 1, words 2]

theorem transport_result {base : Val} {c : Invocation base} {s : Cpu} {memory : Mem}
    (held : KeepsBorrowed (scope base c.cpu) s.mem.read memory.read) (serial : Result c s) :
    Result c {s with mem := memory} := by
  refine ⟨?_, serial.status, serial.stack, serial.returns, serial.live, serial.saved, serial.platform, ?_⟩
  · have reference := serial.reference
    rw [point_agrees held] at reference
    exact reference
  · exact fun p owned outside => (held p owned).trans (serial.unchanged p owned outside)

end Crypto.BlsG1Neg.X86_64

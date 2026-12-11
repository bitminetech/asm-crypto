import Proofs.Ed25519PointEncode.X86FieldSeries

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.SHA512Block.X86_64 (blockObservation seedCall seedCallAccess)
open Crypto.Poly1305.X86_64 (Replay)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice disjointSlices)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory store64_outside)
open Crypto.Poly1305.X86_64 (entered_caller_state)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

private theorem beforeSaved {base : Val} (c : Invocation base) (p : Val)
    (held : (slice (stackRegion c.cpu) 344 48).Contains p) : ¬(bodyRegion c.cpu).Contains p := by
  intro hit
  exact disjointSlices (lo := 0) (lowCount := 336) (hi := 344) (highCount := 48) c.stackValid
    (by simp [stackRegion]) (by simp [stackRegion]) (by decide) (by decide) (by decide) p ⟨hit, held⟩

private theorem holdsSaved {base : Val} (c : Invocation base) (i : Fin 6) (j : Nat) (fit : j < 8) :
    (slice (stackRegion c.cpu) 344 48).Contains
      (savedBase c.cpu + BitVec.ofNat 64 (8 * (5 - i.val)) + BitVec.ofNat 64 j) := by
  let saved := slice (stackRegion c.cpu) 344 48
  have address : saved.base = savedBase c.cpu := by
    change c.cpu.regs.get .rsp - 392#64 + 344#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  rw [← address, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ (stackSliceValid c (by decide) (by decide))
  change 8 * (5 - i.val) + j < 48
  have := i.isLt
  omega

theorem powerEntrySaved {base : Val} (c : Invocation base) (i : Fin 6) :
    (powerEntry c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (8 * (5 - i.val))) =
      c.cpu.regs.get (savedReg i) := by
  have shape :
      (powerEntry c.cpu).mem = (saved c.cpu).mem.writeSize .q (slice (stackRegion c.cpu) 232 8).base (base + 39#64) := by
    rw [powerEntry_effect c]
    change (powerPrepared (saved c.cpu)).mem.writeSize .q ((powerPrepared (saved c.cpu)).regs.get .rsp - 8#64)
      ((powerPrepared (saved c.cpu)).rip + 5#64) = _
    rw [(powerArguments _ (saved_layout c).2.1).memory, powerArgumentStack c, powerPreparedSite c]
    congr 1
    · change c.cpu.regs.get .rsp - 152#64 - 8#64 = c.cpu.regs.get .rsp - 392#64 + 232#64
      bv_omega
    · bv_omega
  have kept : (powerEntry c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (8 * (5 - i.val))) =
      (saved c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (8 * (5 - i.val))) := by
    apply Mem.readN_congr _ _ _ 8
    intro j fit
    rw [shape]
    apply store64_outside
    apply caller_outside_delta _ (stackSliceValid c (by decide) (by decide))
    intro hit
    exact disjointSlices (lo := 232) (lowCount := 8) (hi := 344) (highCount := 48) c.stackValid
      (by simp [stackRegion]) (by simp [stackRegion]) (by decide) (by decide) (by decide) _ ⟨hit, holdsSaved c i j fit⟩
  rw [kept, saved_effect c, (entered_caller_state c.cpu 104#64 4).2.2.2, ← frame_saved_memory .entry c.cpu]
  exact frame_saved_word .entry c.cpu i

theorem FieldOutcome.rootSaved {base : Val} {c : Invocation base} {s : Cpu} (h : FieldOutcome c s) (i : Fin 6) :
    s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (8 * (5 - i.val))) = c.cpu.regs.get (savedReg i) := by
  rw [← powerEntrySaved c i]
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  exact h.kept _ (beforeSaved c _ (holdsSaved c i j fit))

theorem FieldOutcome.rootLink {base : Val} {c : Invocation base} {s : Cpu} (h : FieldOutcome c s) :
    s.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := c.cpu.regs.get .rsp + BitVec.ofNat 64 j
  have held : readFootprint base c.cpu p := .inr (.inr (.inr (.inr (.inr (.inl
    (caller_region_contains_offset _ c.returnFits j fit))))))
  have away : ¬(stackRegion c.cpu).Contains p := fun hit => c.stackShared p hit held
  exact (h.kept p (fun hit => away (stackSliceInside c (by decide) (by decide) p hit))).trans (powerEntryOutside c p away)

structure EncoderResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  bytes : fieldAt out (outputRegion c.cpu).base = (reference (pointAt c.cpu)).2

def instructionBound : Nat :=
  Crypto.Ed25519.FePow.X86_64.instructionBound + 2 * 157 + 2 * 39 + 16 + 13 + 11 + 8

private theorem returnEvents {base : Val} {auth : Authority} {s out : Cpu} {code : List Instr}
    {events : List Event} (ran : Replay encodeImage base auth s code events out)
    (ordinary : ∀ i ∈ code, ∀ t : Cpu, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.Poly1305.X86_64.localAccesses t i) :
    events = blockObservation code s := by
  induction ran with
  | nil => rfl
  | @step s out i code events data _ _ _ seen _ _ ih =>
    have head := ordinary i List.mem_cons_self s
    simp only [blockObservation, head, seen, Option.getD_some,
      ih (fun j h => ordinary j (List.mem_cons_of_mem _ h))]

def prefixEvents (s : Cpu) : List Event :=
  (blockObservation encodeSave s ++ blockObservation encodePowerArgs (saved s)) ++
    [((powerPrepared (saved s)).rip, seedCall powerDisplacement, seedCallAccess (powerPrepared (saved s)))]

set_option maxHeartbeats 3000000 in
theorem chosenEncoder {base : Val} (c : Invocation base) (a : PowerAlignment c) {p : Cpu} {pe : List Event}
    (recip : PowerStage c a p pe) :
    ∃ out events, NativePath base c.auth c.cpu events out ∧ events.length ≤ instructionBound ∧ EncoderResult c out ∧
      ∃ s x y fx xe ye fxe fye, FinishTail c s ∧ ChildEvents c p x y fx xe ye fxe fye ∧
        events = (((prefixEvents c.cpu ++ fieldEvents p x y fx pe xe ye fxe fye) ++
          blockObservation encodeFinishCode s) ++ blockObservation encodeRestore (encodedPointStored s)) := by
  obtain ⟨es, entry, entrySize, entryEq⟩ := powerPrefixPath c
  obtain ⟨s, fs, fields, fieldSize, result, childShape⟩ := serialFields c a recip
  obtain ⟨gs, packing, packSize, packingEq⟩ := NativePath.ofSeedAccess result.finish.path
  have rh := result.finish.returnTail result.rootLink result.rootSaved
  obtain ⟨hs, returnReplay⟩ := rh.path
  have closeSize : hs.length = 8 := returnReplay.event_count
  have returnEq := returnEvents returnReplay (by
    intro i h u
    simp only [encodeRestore, Crypto.HMACSHA256.X86_64.returnCode, Crypto.HMACSHA256.X86_64.returnSlots,
      Crypto.HMACSHA256.X86_64.popInstruction, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  let out := returned (encodedPointStored s)
  let boundary := rh.effect
  refine ⟨out, _, ((entry.append fields).append packing).append (.ofEncoder returnReplay), ?_, ?_, ?_⟩
  · simp only [List.length_append, instructionBound, entrySize, packSize, closeSize]
    change _ + _ + 11 + 8 ≤ _
    omega
  · refine ⟨boundary.pc, boundary.live, boundary.stack, boundary.status, boundary.saved, ?_⟩
    have same : memoryWords out (outputRegion c.cpu).base =
        memoryWords (encodedPointStored s) (outputRegion c.cpu).base := by
      unfold memoryWords out
      rw [boundary.memory]
    unfold fieldAt
    rw [same, result.finish.words, result.bytes]
  · obtain ⟨x, y, fx, xe, ye, fxe, fye, pub, pathShape⟩ := childShape
    exact ⟨s, x, y, fx, xe, ye, fxe, fye, result.finish, pub, by
      rw [entryEq, pathShape, packingEq, returnEq]
      rfl⟩

theorem serialEncoder {base : Val} (c : Invocation base) (a : PowerAlignment c) :
    ∃ out events, NativePath base c.auth c.cpu events out ∧ events.length ≤ instructionBound ∧ EncoderResult c out := by
  obtain ⟨_, _, pow⟩ := serialPower c a
  obtain ⟨out, events, path, count, result, _⟩ := chosenEncoder c a pow
  exact ⟨out, events, path, count, result⟩

end Crypto.Ed25519.PointEncode.X86_64
